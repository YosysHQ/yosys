NetView and NetTracker
----------------------

Design
~~~~~~

Many passes rename, merge, flatten or remove cells and wires. A tool that
keeps its own data about netlist objects, such as the timing constraints of
the OpenSTA plugin `opensta_net <https://github.com/YosysHQ/opensta_net>`_,
has to find those objects again after each pass.

``NetView`` (:file:`kernel/netview/netview.h`) is a read-only, bit-level
snapshot of a design with its hierarchy unfolded. The top module and every cell
below it become an ``Instance``, with a ``Pin`` per port bit and a ``Net`` per
signal bit that reaches a pin. A module used twice gets two copies of
everything. An instance is the top, a scope (a cell of a module that is not a
blackbox or whitebox) or a leaf (any other cell). The records live in the
``Netlist`` namespace. Instance ids count from 0 (the top), pin and net ids
from 1, so pin ``n`` is ``pins()[n - 1]``.

The view looks through `$connect` and `$barrier` cells, and gives them,
`$input_port` and `$scopeinfo` no instance. Leaf ports come from the
``Netlist::CellLibrary`` you pass to the constructor, else from a blackbox
module, else from the Yosys cell types. The view does not follow the design.
``upToDate()`` turns false when the module list, the top, or the cells, wires
or connections of a module in the view change. The RTLIL pointers in the
records are only safe while it is true.
The caller checks it, and ``checkpoint()`` asserts it.

``NetTracker`` (:file:`kernel/netview/nettrack.h`) finds the objects of an old
view again in a new one. ``checkpoint()`` writes a ``netview_ref`` id attribute
on each object you want to follow and puts `$barrier` cells at its pins, so
optimizations cannot merge or remove it. After your passes,
``resolve()`` reads the ids back in a new view and tells you what each object
turned into.

Usage
~~~~~

Run `hierarchy -top` and `proc` first. ``NetView::buildable()`` tells you why
a design has no view.

Put the objects you want to follow in a ``TrackedRef``. A ref holds pins,
instances or nets, one kind per ref, and never the top instance.

.. code-block:: cpp
   :caption: Follow the first pin of the top module through `flatten`

   NetTracker tracker;
   auto view = std::make_unique<NetView>(design);
   const Netlist::Pin *pin = &view->pins()[0];
   TrackedRef ref = {.kind = TrackedRef::Kind::Pin, .pins = {pin}};
   tracker.checkpoint(*view, {&ref});

   Pass::call(design, "flatten");

   view = std::make_unique<NetView>(design);
   tracker.resolve(*view, {&ref});
   if (ref.gone)
       log("lost the ref\n");

``checkpoint()`` needs an up-to-date view and keeps it up to date, so you can
go on using it.
``resolve()`` matches refs by position, so pass the same refs in the same
order. It never reads the old view, and you can call it again with a newer
one.

Make a new checkpoint after your own changes to the design, before the next
pass.

After ``resolve()``, a ref holds what its objects turned into:

- A pin with a barrier becomes the pins now on its side of the barrier. A load
  pin that a pass moved off its barrier stays itself, unless a pass retyped its
  cell.
  A load pin whose cell became a wire, so that its side reaches an output port
  or another barrier, keeps the leaf loads on its side and also gets ``loads``.
- A cell that a pass split or replaced becomes the cells now between its old
  barriers. ``port_cuts`` lists the pins on each old port. A cell that kept
  its id stays the ref, unless a new cell that other logic feeds drives one of
  its old outputs, like a sibling of a ``_TECHMAP_REPLACE_`` cell. Then it is
  ``gone`` and becomes the cells between too, or stays the kept cell if no other
  cell is between. When cells remain, ``partial`` is set when a wire or a cell
  beside them drives an old output. A cell that only they feed, like an inverter
  after QN, and a tie cell do not count.
- If nothing is left between the barriers of a gone pin or cell, for example
  because a pass turned a cell into a wire, ``loads`` holds the pins behind
  them. A cell with an inout pin gets none. The next ``checkpoint()`` anchors
  these for a gone pin ref.
- Else ``gone`` is set only if none of the objects were found.

Barriers
~~~~~~~~

Ids alone do not stop a pass from merging or removing an object. So
``checkpoint()`` puts a `$barrier` between each ref pin and its net, on
every pin of a leaf ref cell and at the leaf drivers of a ref net. Leaf ref
cells get ``keep`` and scope ref cells get ``keep_hierarchy``. So does a
scope with a private name above a ref, because `flatten` only keeps scope
names below public ones, and the scope of a hierarchical pin ref and each scope
a net ref is in or touches, so `flatten` dissolves no ref. Inout, constant
and unconnected pins and top ports get no barrier, so the cell of such a leaf
pin gets ``keep``. A leaf load pin ref, also one of `set_false_path -through`,
gets a barrier at each output of its cell too, so no pass folds later cells
into a path around the pin.
A kept scope keeps its parents.

The view unfolds the hierarchy, so a ref names one instance, and only that
instance comes back from ``resolve()``.

``unprotect()`` removes only the barriers, keep attributes and cut marks that
the tracker added. The tracker writes ``keep`` and ``keep_hierarchy`` with the
value ``"netview"``, so a user keep stays. The ids, depths and ``hdlname`` stay,
so ``resolve()`` still finds cells, leaf pins and nets. Call it before you write
the design out.

Limits
~~~~~~

- A design needs a top module, with no processes in it or below it.
- The constructor fails with ``log_cmd_error`` on a connected leaf with no port
  model.
- A net has one name, so its alias wires are not names of it. A constant net has
  none.
- ``upToDate()`` misses changes of cell parameters and attributes.
- Use one tracker per design, from one thread.
- ``resolve()`` finds cells and pins by id only. Without a barrier, one is lost
  when a pass drops its attributes.
- A driver pin ref that a pass moves off its barrier to another net is lost.
- A flatten copy is lost if its `$scopeinfo` is gone before ``resolve()``, so
  `flatten -noscopeinfo` is not supported.
- `abc9` drops the barrier ids, so a ref on logic that it maps is lost.
- Barriers keep the neighbor cells of a ref. They go into the module, so every
  instance of it is optimized less. Run `flatten` or `uniquify` first.
- A pass that folds the logic inside a kept scope into a port to port
  feedthrough moves paths off a hierarchical pin ref, and OpenSTA does not
  apply the ref to that feedthrough.
