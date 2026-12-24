.. _sec:attributes:

Attributes
----------

Attributes are a mechanism of Verilog and similar languages
to provide various kinds of information from the user
to EDA tools like Yosys. Yosys then "knows" some of them,
and does its best to keep the rest untouched.
See :doc:`/using_yosys/verilog` for the list of known attributes.

.. Among the attributes Yosys understands, some kinds are worth telling apart
.. by what is lost when one is discarded:

.. - *Semantic attributes* are part of what the design means. Discarding one
..   changes the function a module implements. Examples are ``init``,
..   ``anyseq``, ``full_case`` and ``parallel_case``.
.. - *Optimization attributes* can change the
..   quality of the result, for example the area of a synthesized chip,
..   but don't directly control module function so dropping them can't
..   make the synthesized result logically incorrect.
..   An example is ``keep``.
.. - *Debug attributes* exist only to be helpful. Losing them might be
..   disappointing and break scripts that expect it not to happen, but their
..   presence, absence or value is never going to affect correctness or quality.
..   Examples are ``src``, ``hdlname`` and ``scopename``.

Generally attributes are internally implemented as integer or string constants,
but some have a special implementation that makes it
easier and more efficient for Yosys to work with.
We call these attributes "specialized", as opposed to "plain".
Specialized attributes are interned per ``Design`` and stored in
``AttrObject::attributes`` outside its dictionary. So far the only one is
``src``, see :ref:`sec:specialized_attributes`.

Access by constant name
^^^^^^^^^^^^^^^^^^^^^^^

``at()``, ``[]``, ``emplace()``, ``erase()`` and the ``get_`` and ``set_`` methods of
``AttrObject::attributes`` handle only plain attributes. They take constant
names, which are checked during compilation:

.. code-block:: cpp

   cell->attributes.set_bool(ID::keep);

A name only known at runtime could turn out to be a specialized attribute, so
passing a runtime-known IdString is deprecated, and asserts that it isn't specialized.
``has()`` is the exception: it takes any name, ``src`` included.

``count()``, ``find()``, ``empty()``, ``size()`` and iteration are legacy and only see
plain attributes.

Import and export
^^^^^^^^^^^^^^^^^

The functions in ``kernel/attributes/import_export.h`` take any attribute name
and represent values as ``Const``. These are used in frontends and backends
where conversion to/from ``Const`` is needed. Otherwise, specialized attributes
should be constructed with specialized methods, see :ref:`sec:specialized_attributes`.

.. code-block:: cpp

   import_attribute(cell, name, value);
   remove_attribute(cell, name);
   std::optional<RTLIL::Const> value = export_attribute(cell, name);

   for (auto &[name, value] : export_attributes(cell))
   	write_parameter(name, value);

``import_attributes()`` replaces all attributes of an object with a dictionary.

These functions and the transfer functions find the design through the module
that owns each object. An object without a ``module`` member, such as a memory
port, is passed together with its module:

.. code-block:: cpp

   import_attribute({module, &port}, name, value);

Attribute transfer
^^^^^^^^^^^^^^^^^^

Passes set an object's attributes from another object with one of four
operations. If an object replaces another, or is built from
that object alone:

.. code-block:: cpp

   copy_attributes(new_obj, old_obj);

An object that another one is merged into absorbs its attributes:

.. code-block:: cpp
   :caption: Absorbing attributes in `opt_merge`
   :name: srcpool_merge

   absorb_attributes(keep_cell, remove_cell);
   module->remove(remove_cell);

This is also used for cells produced from a source cell that don't
in some way carry its "identity", like the internal nodes
of a technology mapping step, since they don't produce the output bits
of that source cell.

An object that covers only some bits of another slices its
attributes, such as a wire that a pass like `splitnets` could make
from the lowest two bits of another:

.. code-block:: cpp

   slice_attributes(new_wire, wire, {0, 1});

An object that takes the place of another object, but keeps its own attributes,
copies missing attributes from the other object.
To do this, for example in `techmap`, a cell named ``_TECHMAP_REPLACE_``
does this:

.. code-block:: cpp

   fill_attributes(new_cell, replaced_cell);

What the target gets from the source depends on the attribute and operation:

.. list-table::
   :header-rows: 1

   * - Attribute
     - Copy
     - Absorb
     - Slice
     - Fill
   * - ``src``
     - copied
     - merged
     - copied
     - copied if the target has none
   * - plain
     - replaces the target's
     - not copied
     - not copied
     - copied unless the target has them

``copy_specialized_attributes()``, ``absorb_specialized_attributes()``, ``slice_specialized_attributes()`` and
``fill_specialized_attributes()`` work on specialized attributes only.

All of them are declared in ``kernel/attributes/transfer.h``. They re-intern the
specialized attributes when the two objects belong to different designs.

.. _sec:specialized_attributes:

Specialized attributes
----------------------

Source location interning
^^^^^^^^^^^^^^^^^^^^^^^^^

A ``src`` value is a set of source locations. Each location is an
``IdString`` in the design's ``TwinePool``: the file name is a root twine and
``:<line>.<column>-<line>.<column>`` is a suffix on it, so a file name is
stored once no matter how many locations point into it.
``SrcSet`` is a sorted and deduplicated vector of such twines, interned in a
per-``Design`` ``SrcPool``.

A frontend that knows the file, line, and column of a location builds it with
``SrcPool::file()`` and ``SrcPool::location()`` and interns one or more such
locations as a set with ``SrcPool::add()``.

``SrcPool::add_parsed()`` takes a location string in the format of the old ``src``
attribute and splits it. It splits the string on ``|`` into locations, and
each location at its last ``:`` into the file name and the suffix. A location
without such a colon becomes a single root twine. As with the old attribute,
a file name containing ``|`` can't be distinguished from multiple locations.

``AttrObject::attributes`` holds a 32-bit ``SrcRef`` index into that pool, or
``SrcRef::Null`` when it has no source location.

When a pass builds a new object out of several others, it merges their source
locations, as `share` does:

.. code-block:: cpp

   copy_specialized_attributes(supercell, c1);
   absorb_specialized_attributes(supercell, c2);

Migration from ``src`` attributes
---------------------------------

Rewrites
^^^^^^^^

Conceptually, only frontends should create entirely new source locations,
and only backends and logging should read their values.
"Middle-end" passes shouldn't build or parse locations at all.
In their local or global rewrites, they should use the appropriate
transfer mechanism as documented above. For example:

.. code-block:: diff

   -new_cell->set_src_attribute(cell->get_src_attribute());
   +copy_attributes(new_cell, cell);

.. code-block:: diff

   -cell->add_strpool_attribute(ID::src, other->get_strpool_attribute(ID::src));
   +absorb_attributes(cell, other);

``set_src_attribute()``, ``get_src_attribute()``, ``set_strpool_attribute()``
and ``add_strpool_attribute()`` are gone. To get a location as a string, such as
for a log message, use ``src_string()``:

.. code-block:: diff

   -std::string src = cell->get_src_attribute();
   +std::string src = src_string(cell);

``src_locations()`` returns the location twines, in storage order
rather than the sorted order of ``src_string()``:

.. code-block:: diff

   -for (auto &s : cell->get_strpool_attribute(ID::src))
   +for (IdString loc : src_locations(cell))
   +	std::string s = cell->twines().str(loc);

To test for a location, use ``has_src()``:

.. code-block:: diff

   -if (cell->has_attribute(ID::src))
   +if (cell->attributes.has_src())

The cell-creating ``Module`` helpers take a ``SrcRef`` instead of a string:

.. code-block:: diff

   -module->addAnd(NEW_ID, a, b, y, false, cell->get_src_attribute());
   +module->addAnd(NEW_ID, a, b, y, false, cell->attributes.get_src());

``Module::addCell(name, other)``, ``addMemory(name, other)``,
``addProcess(name, other)`` and ``Module::clone()`` copy the source location
along with the object, so there is no need to copy it again afterwards.
``FfData`` is an ``AttrObject`` like ``Mem``, so it carries the location of a
flip-flop along with its attributes, and ``FfData::emit()`` sets both on the new
cell.

Inside processes, ``SyncAction::attributes``, ``CaseRule::compare_attributes``
and ``SwitchRule::signal_attributes`` are ``SpecializedAttributes``, which hold
only specialized attributes, and ``Process::walk_specialized()`` visits all of
them. ``CaseRule`` and ``SwitchRule`` know their module, so they
are constructed with it, and ``clone()`` takes the module of the copy:

.. code-block:: diff

   -RTLIL::CaseRule *cs = new RTLIL::CaseRule;
   +RTLIL::CaseRule *cs = new RTLIL::CaseRule(module);

.. code-block:: diff

   -RTLIL::SwitchRule *sw = other_sw->clone();
   +RTLIL::SwitchRule *sw = other_sw->clone(module);

The attribute methods of ``AttrObject`` continue to work but are
moved into ``attributes`` for nicer code:

.. code-block:: diff

   -if (cell->get_bool_attribute(ID::keep))
   +if (cell->attributes.get_bool(ID::keep))

Names only known at runtime and whole dictionaries need import, export or
transfer:

.. code-block:: diff

   -cell->attributes[name] = value;
   +import_attribute(cell, name, value);

   -cell->attributes.erase(name);
   +remove_attribute(cell, name);

   -if (cell->has_attribute(name))
   +if (cell->attributes.has(name))

   -cell->attributes = dictionary;
   +import_attributes(cell, dictionary);

   -new_cell->attributes = cell->attributes;
   +copy_attributes(new_cell, cell);

A ``SrcRef`` is valid only in its own ``Design``. ``Module::clone(Design *)`` and
the transfer functions re-intern source locations into the target design; for a
bare handle, use ``SrcPool::copy_from()``:

.. code-block:: cpp

   auto old_src = thing->attributes.get_src();
   auto new_src = src_pool(dst_design).copy_from(src_pool(src_design), old_src);
   dst->attributes.set_src(new_src);

Python helpers
^^^^^^^^^^^^^^

``pyosys`` exposes ``SrcRef`` as an opaque handle: ``SrcRef()`` and
``SrcRef.Null`` are the null handle, handles compare with ``==`` and can't be
hashed. ``attributes`` of every object has some of the C++ methods, such as
``has()``, ``get_bool()`` and ``get_src()``. ``src_pool()`` on ``Design``, ``Module``,
``Wire``, ``Memory``, ``Cell``, ``Process``, ``CaseRule`` and ``SwitchRule``
returns the design's pool. It offers ``add_parsed()``, ``merge()``, ``str()`` and
``locations()``, and ``locations()`` returns the locations of a set as a list of
strings. Python has no structured way to build locations yet, so locations are
set from strings, by attribute name.

.. code-block:: diff

   -cell.set_src_attribute("top.v:3.5-3.9")
   +cell.attributes.set_string("\\src", "top.v:3.5-3.9")

.. code-block:: diff

   -src = cell.get_src_attribute()
   +src = cell.src_pool().str(cell.attributes.get_src())

.. code-block:: diff

   -module.addAnd("\\and", a, b, y, src=cell.get_src_attribute())
   +module.addAnd("\\and", a, b, y, src=cell.attributes.get_src())


RTLIL
^^^^^

`write_rtlil` refers to source locations instead of spelling them out. A
single location is written as ``@<twine>``, a reference into the ``twines``
section. A set of several locations is written as ``$<set>``, a reference
into a ``srcs`` section of the ``metadata`` block, with one ``set <set> <twine>...`` line per set.
Sets are numbered in the order of first use, so the numbers don't depend on
memory allocation:

.. code-block:: text

   metadata
     srcs
       set 0 1055 1056
     end
   end
   ...
     attribute \src "$0"  # top.v:3.5-3.9|top.v:4.5-4.9
     attribute \src "@1055"  # top.v:3.5-3.9

Inside processes, an ``attribute \src`` line before ``assign`` or ``update``
holds the location of that action. ``attribute $signal_src`` before ``switch``
and ``attribute $compare_src`` before ``case`` hold the locations of the switch
signal and of the case values. These two ``$`` names are reserved for this.

`read_rtlil` still accepts plain location strings, so older RTLIL files can
be read in. :yoscrypt:`write_rtlil -readable` writes plain strings for older Yosys
versions, and leaves out the locations inside processes.


Implementation details
----------------------

The integer behind a ``SrcRef`` depends on allocation order, so it must never
decide synthesis results. ``SrcRef`` therefore has no ordering, no hash and no
public accessor for its integer: it can't be a key of a ``dict`` or ``pool`` or
be sorted. ``SrcPool::Marks`` is a deduplicating set of ``SrcRef``\ s that
iterates in insertion order, for the few places that need it.

Sets are garbage collected in `opt_clean`. Like an ``IdString``, a ``SrcRef`` held outside
the design is not a root, so it must not be kept across passes. A ``SrcRef``
used with the wrong design or after its set was collected is caught by the
checks described in :doc:`provenance`.
