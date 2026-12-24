/*
 *  yosys -- Yosys Open SYnthesis Suite
 *
 *  Copyright (C) 2012  Claire Xenia Wolf <claire@yosyshq.com>
 *
 *  Permission to use, copy, modify, and/or distribute this software for any
 *  purpose with or without fee is hereby granted, provided that the above
 *  copyright notice and this permission notice appear in all copies.
 *
 *  THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES
 *  WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF
 *  MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR
 *  ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES
 *  WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN
 *  ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF
 *  OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
 */

// <!-- generated includes -->
#include <pybind11/pybind11.h>
#include <pybind11/native_enum.h>
#include <pybind11/functional.h>

// duplicates for LSPs
#include "kernel/register.h"
#include "kernel/yosys_common.h"

#include "pyosys/hashlib.h"
#include "kernel/attributes/import_export.h"

namespace py = pybind11;

USING_YOSYS_NAMESPACE

using std::set;
using std::function;
using std::ostream;
using namespace RTLIL;

#include "wrappers.inc.cc"

namespace pyosys {
	struct Globals {};

	static bool name_renderable(const RTLIL::PooledName &n)
	{
		return n.pool() != nullptr || n.ref().empty() || ID::is_static(n.ref());
	}

	static std::string name_str(const RTLIL::PooledName &n)
	{
		if (!name_renderable(n))
			throw std::runtime_error(
				"this name has no twine pool to resolve against; render it with Design.str(name)");
		return n.str();
	}

	static std::string name_repr(const RTLIL::PooledName &n)
	{
		if (n.ref().empty())
			return "<IdString Null>";
		if (!name_renderable(n))
			return stringf("<IdString #%zu%s>", n.ref().untag().raw(), n.ref().isPublic() ? " public" : "");
		return stringf("<IdString %s>", n.str());
	}

	static py::ssize_t name_hash(const RTLIL::PooledName &n)
	{
		if (!name_renderable(n))
			return py::hash(py::int_(n.ref().raw()));
		return py::hash(py::str(n.str()));
	}

	static bool name_lt(const RTLIL::PooledName &lhs, const RTLIL::PooledName &rhs)
	{
		return name_str(lhs) < name_str(rhs);
	}
	static RTLIL::Design *owning_design(RTLIL::Design &design) { return &design; }
	static RTLIL::Design *owning_design(RTLIL::Module &module) { return module.design; }
	template<typename T>
	static RTLIL::Design *owning_design(T &obj) { return obj.module ? obj.module->design : nullptr; }
	static TwinePool *twine_pool(RTLIL::Design *design) { return design ? &design->twines() : nullptr; }

	static std::vector<std::string> src_location_strings(const SrcPool &self, SrcRef ref)
	{
		std::vector<std::string> out;
		for (IdString loc : self.locations(ref))
			out.push_back(self.twines.str(loc));
		return out;
	}

	static std::string design_str(RTLIL::Design &self, const RTLIL::PooledName &name)
	{
		if (name_renderable(name))
			return name.str();
		return self.twines().str(name.ref());
	}

	static bool lookup_constid(const std::string &text, RTLIL::IdString &out)
	{
		try {
			out = ID::lookup(text);
			return true;
		} catch (...) {
			return false;
		}
	}

	struct PyName {
		RTLIL::PooledName name;
		std::weak_ptr<const RTLIL::Design> design;
		size_t pool_serial = 0;

		explicit PyName(RTLIL::IdString id) : name(id) {}
		PyName(const RTLIL::Design *design, RTLIL::IdString id) : name(design, id)
		{
			if (design) {
				this->design = design->weak_from_this();
				pool_serial = design->twines().serial();
			}
		}
	};

	static bool alive(const PyName &n)
	{
		if (n.name.pool() == nullptr)
			return true;
		auto design = n.design.lock();
		return design && design->twines().serial() == n.pool_serial;
	}

	static const RTLIL::PooledName &live(const PyName &n)
	{
		if (!alive(n))
			throw std::runtime_error("this name belongs to a design that no longer exists");
		return n.name;
	}

	static PyName design_id_add(RTLIL::Design &self, const std::string &name)
	{
		return PyName(&self, self.twines().add(name));
	}

	struct NameArg {
		RTLIL::PooledName name;
		std::string text;
		bool is_text = false;
	};

	static bool name_eq(const RTLIL::PooledName &lhs, const NameArg &rhs)
	{
		return name_str(lhs) == (rhs.is_text ? rhs.text : name_str(rhs.name));
	}

	static RTLIL::IdString resolve_name(TwinePool *pool, const NameArg &arg, bool create)
	{
		if (!arg.is_text) {
			RTLIL::IdString ref = arg.name.ref();
			const TwinePool *src = arg.name.pool();
			if (ref.empty() || ID::is_static(ref) || src == nullptr || pool == nullptr || src == pool)
				return ref;
			return create ? pool->copy_from(*src, ref) : pool->find_from(*src, ref);
		}
		const std::string &text = arg.text;
		if (text.empty() || (text[0] != '\\' && text[0] != '$'))
			throw py::value_error("RTLIL names must start with '\\' or '$', got '" + text + "'");
		RTLIL::IdString id;
		if (lookup_constid(text, id))
			return id;
		if (pool == nullptr)
			throw py::value_error("cannot resolve name '" + text + "': the object is not part of a design");
		return create ? pool->add(text) : pool->find(text);
	}

	template<typename Owner>
	static RTLIL::IdString resolve_name(Owner &self, const NameArg &arg, bool create)
	{
		return resolve_name(twine_pool(owning_design(self)), arg, create);
	}

	template<typename Owner>
	static PyName pooled_name(Owner &self, RTLIL::IdString id)
	{
		return PyName(owning_design(self), id);
	}
}

namespace pybind11 {
namespace detail {

template <> struct type_caster<Yosys::RTLIL::PooledName> {
public:
	PYBIND11_TYPE_CASTER(Yosys::RTLIL::PooledName, const_name("IdString"));

	bool load(handle src, bool)
	{
		if (!isinstance<pyosys::PyName>(src))
			return false;
		value = pyosys::live(src.cast<const pyosys::PyName &>());
		return true;
	}
};

template <> struct type_caster<Yosys::RTLIL::IdString> {
public:
	PYBIND11_TYPE_CASTER(Yosys::RTLIL::IdString, const_name("IdString"));

	bool load(handle src, bool)
	{
		if (!src)
			return false;
		if (isinstance<pyosys::PyName>(src)) {
			value = pyosys::live(src.cast<const pyosys::PyName &>()).ref();
			return true;
		}
		if (PyUnicode_Check(src.ptr()))
			return pyosys::lookup_constid(src.cast<std::string>(), value);
		return false;
	}

	static handle cast(Yosys::RTLIL::IdString src, return_value_policy, handle)
	{
		return pybind11::cast(pyosys::PyName(src)).release();
	}
};

template <> struct type_caster<pyosys::NameArg> {
public:
	PYBIND11_TYPE_CASTER(pyosys::NameArg, const_name("IdString | str"));

	bool load(handle src, bool)
	{
		if (!src)
			return false;
		if (isinstance<pyosys::PyName>(src)) {
			value.name = pyosys::live(src.cast<const pyosys::PyName &>());
			value.is_text = false;
			return true;
		}
		if (PyUnicode_Check(src.ptr())) {
			value.text = src.cast<std::string>();
			value.is_text = true;
			return true;
		}
		return false;
	}
};

}
}

namespace pyosys {

	static py::object design_id_find(RTLIL::Design &self, const std::string &name)
	{
		RTLIL::IdString ref = self.twines().find(name);
		if (ref.empty())
			return py::none();
		return py::cast(PyName(&self, ref));
	}

	struct SelectedMember {
		RTLIL::AttrObject *obj;
		PyName name;
	};

	static py::list module_selected_members(RTLIL::Module &self)
	{
		py::list out;
		for (auto &member : self.selected_members())
			out.append(SelectedMember{member.obj, PyName(self.design, member.name.ref())});
		return out;
	}

	static py::list module_ports(RTLIL::Module &self)
	{
		RTLIL::Design *design = owning_design(self);
		py::list out;
		for (RTLIL::IdString port : self.ports)
			out.append(py::cast(PyName(design, port)));
		return out;
	}

	template<typename View>
	static RTLIL::IdString view_name(const View &view, const NameArg &name, bool create)
	{
		return resolve_name(twine_pool(view.design()), name, create);
	}

	template<typename View>
	static py::object view_get(const View &view, const NameArg &name, py::object fallback)
	{
		auto value = view.lookup(view_name(view, name, false));
		return value ? py::cast(*value, View::policy) : fallback;
	}

	template<typename View>
	static py::object view_at(const View &view, const NameArg &name)
	{
		py::object value = view_get(view, name, py::object());
		if (!value)
			throw py::key_error(name.is_text ? name.text : name_repr(name.name));
		return value;
	}

	template<typename View>
	static py::list view_keys(const View &view)
	{
		py::list out;
		for (auto &[id, value] : view.entries())
			out.append(PyName(view.design(), id));
		return out;
	}

	template<typename View>
	static py::list view_values(const View &view)
	{
		py::list out;
		for (auto &[id, value] : view.entries())
			out.append(py::cast(value, View::policy));
		return out;
	}

	template<typename View>
	static py::list view_items(const View &view)
	{
		py::list out;
		for (auto &[id, value] : view.entries())
			out.append(py::make_tuple(PyName(view.design(), id), py::cast(value, View::policy)));
		return out;
	}

	template<typename View>
	static void view_assign(View view, py::handle source)
	{
		dict<RTLIL::IdString, typename View::Value> fresh;
		py::object pairs = py::hasattr(source, "items") ? source.attr("items")() : py::reinterpret_borrow<py::object>(source);
		for (py::handle pair : pairs) {
			py::tuple kv = py::reinterpret_borrow<py::tuple>(pair);
			fresh[view_name(view, kv[0].cast<NameArg>(), true)] = kv[1].cast<typename View::Value>();
		}
		view.replace(std::move(fresh));
	}

	template<typename View>
	static py::class_<View> bind_view(py::module &m, const char *name, bool writable)
	{
		auto cls = py::class_<View>(m, name)
			.def("__getitem__", &view_at<View>)
			.def("get", &view_get<View>, py::arg("name"), py::arg("default") = py::none())
			.def("__contains__", [](const View &v, const NameArg &key) { return v.lookup(view_name(v, key, false)).has_value(); })
			.def("__contains__", [](const View &, py::object) { return false; })
			.def("__len__", [](const View &v) { return v.entries().size(); })
			.def("__iter__", [](const View &v) { return py::iter(view_keys(v)); })
			.def("keys", &view_keys<View>)
			.def("values", &view_values<View>)
			.def("items", &view_items<View>)
			.def("__repr__", [](const View &v) { return "<" + std::string(py::str(py::dict(view_items(v)))) + ">"; });
		if (writable)
			cls.def("__setitem__", [](View &v, const NameArg &key, const typename View::Value &value) { v.set(view_name(v, key, true), value); })
				.def("__delitem__", [](View &v, const NameArg &key) { view_at(v, key); v.erase(view_name(v, key, false)); });
		return cls;
	}

	template<typename T>
	struct NameMapView {
		using Value = T;
		using Map = dict<RTLIL::IdString, Value>;
		RTLIL::Design *owner;
		Map *map;

		static constexpr py::return_value_policy policy =
			std::is_pointer_v<Value> ? py::return_value_policy::reference : py::return_value_policy::copy;

		RTLIL::Design *design() const { return owner; }
		const Map &entries() const { return *map; }
		std::optional<Value> lookup(RTLIL::IdString id) const { auto it = map->find(id); return it == map->end() ? std::nullopt : std::optional<Value>(it->second); }
		void set(RTLIL::IdString id, const Value &value) { (*map)[id] = value; }
		void erase(RTLIL::IdString id) { map->erase(id); }
		void replace(Map fresh) { *map = std::move(fresh); }
	};

	struct AttributesView {
		using Value = RTLIL::Const;
		using Map = dict<RTLIL::IdString, Value>;
		AttrTarget target;

		static constexpr py::return_value_policy policy = py::return_value_policy::copy;

		RTLIL::Design *design() const { return target.owner->design; }
		Map entries() const { return export_attributes({target.owner, target.object}).to_dict(); }
		std::optional<Value> lookup(RTLIL::IdString id) const { return export_attribute({target.owner, target.object}, id); }
		void set(RTLIL::IdString id, const Value &value) { import_attribute(target, id, value); }
		void erase(RTLIL::IdString id) { remove_attribute(target, id); }
		void replace(Map fresh) { import_attributes(target, std::move(fresh)); }
	};

	template<typename Owner, typename Value>
	static NameMapView<Value> name_view(Owner &owner, dict<RTLIL::IdString, Value> &map)
	{
		return {owning_design(owner), &map};
	}

	template<typename Owner, typename PyClass, typename Member>
	static void def_name_dict(PyClass &&cls, const char *name, Member member, bool writable)
	{
		auto getter = [member](Owner &self) { return name_view(self, self.*member); };
		if (writable)
			cls.def_property(name, getter, [member](Owner &self, py::object source) { view_assign(name_view(self, self.*member), source); });
		else
			cls.def_property_readonly(name, getter);
	}

	static RTLIL::Const attribute_value(const AttributesView &view, const NameArg &name)
	{
		return export_attribute({view.target.owner, view.target.object}, view_name(view, name, false)).value_or(RTLIL::Const());
	}

	static void set_attribute_value(AttributesView view, const NameArg &name, const RTLIL::Const &value)
	{
		view.set(view_name(view, name, true), value);
	}

	static void unset_attribute(AttributesView view, const NameArg &name)
	{
		view.erase(view_name(view, name, false));
	}

	static bool attribute_has(const AttributesView &view, const NameArg &name)
	{
		return view.target.object->attributes.has(view_name(view, name, false));
	}

	static void attribute_set_bool(AttributesView view, const NameArg &name, bool value)
	{
		if (value)
			set_attribute_value(view, name, RTLIL::Const(1));
		else
			unset_attribute(view, name);
	}

	static void attribute_set_string(AttributesView view, const NameArg &name, const std::string &value)
	{
		if (value.empty())
			unset_attribute(view, name);
		else
			set_attribute_value(view, name, RTLIL::Const(value));
	}

	static bool attribute_get_bool(const AttributesView &view, const NameArg &name) { return attribute_value(view, name).as_bool(); }
	static std::string attribute_get_string(const AttributesView &view, const NameArg &name) { return attribute_value(view, name).decode_string(); }
	static pool<std::string> attribute_get_strpool(const AttributesView &view, const NameArg &name) { return decode_strpool(attribute_value(view, name)); }
	static std::vector<int> attribute_get_intvec(const AttributesView &view, const NameArg &name) { return decode_intvec(attribute_value(view, name)); }
	static void attribute_set_intvec(AttributesView view, const NameArg &name, const std::vector<int> &data) { set_attribute_value(view, name, encode_intvec(data)); }
	static std::vector<std::string> attribute_get_hdlname(const AttributesView &view) { return view.target.object->attributes.get_hdlname(); }
	static void attribute_set_hdlname(AttributesView view, const std::vector<std::string> &hierarchy) { view.target.object->attributes.set_hdlname(hierarchy); }
	static SrcRef attribute_get_src(const AttributesView &view) { return view.target.object->attributes.get_src(); }
	static void attribute_set_src(AttributesView view, SrcRef ref) { view.target.object->attributes.set_src(ref); }
	static bool attribute_has_src(const AttributesView &view) { return view.target.object->attributes.has_src(); }

	static void bind_attributes_view(py::module &m)
	{
		bind_view<AttributesView>(m, "AttributesView", true)
			.def("has", &attribute_has, py::arg("name"))
			.def("get_bool", &attribute_get_bool, py::arg("name"))
			.def("set_bool", &attribute_set_bool, py::arg("name"), py::arg("value") = true)
			.def("get_string", &attribute_get_string, py::arg("name"))
			.def("set_string", &attribute_set_string, py::arg("name"), py::arg("value"))
			.def("get_strpool", &attribute_get_strpool, py::arg("name"))
			.def("get_intvec", &attribute_get_intvec, py::arg("name"))
			.def("set_intvec", &attribute_set_intvec, py::arg("name"), py::arg("data"))
			.def("get_hdlname", &attribute_get_hdlname)
			.def("set_hdlname", &attribute_set_hdlname, py::arg("hierarchy"))
			.def("get_src", &attribute_get_src)
			.def("set_src", &attribute_set_src, py::arg("ref"))
			.def("has_src", &attribute_has_src);
	}

	template<typename Owner, typename PyClass>
	static void def_attributes(PyClass &&cls)
	{
		cls.def_property("attributes", [](Owner &self) { return AttributesView{&self}; }, [](Owner &self, py::object source) { view_assign(AttributesView{&self}, source); })
			.def("src_pool", [](Owner &self) -> SrcPool & { return src_pool(&self); }, py::return_value_policy::reference_internal)
			.def("has_attribute", [](Owner &self, const NameArg &name) { return attribute_has(AttributesView{&self}, name); }, py::arg("name"))
			.def("get_bool_attribute", [](Owner &self, const NameArg &name) { return attribute_get_bool(AttributesView{&self}, name); }, py::arg("name"))
			.def("get_string_attribute", [](Owner &self, const NameArg &name) { return attribute_get_string(AttributesView{&self}, name); }, py::arg("name"))
			.def("get_strpool_attribute", [](Owner &self, const NameArg &name) { return attribute_get_strpool(AttributesView{&self}, name); }, py::arg("name"))
			.def("get_intvec_attribute", [](Owner &self, const NameArg &name) { return attribute_get_intvec(AttributesView{&self}, name); }, py::arg("name"))
			.def("set_intvec_attribute", [](Owner &self, const NameArg &name, const std::vector<int> &data) { attribute_set_intvec(AttributesView{&self}, name, data); }, py::arg("name"), py::arg("data"))
			.def("set_bool_attribute", [](Owner &self, const NameArg &name, bool value) { attribute_set_bool(AttributesView{&self}, name, value); }, py::arg("name"), py::arg("value") = true)
			.def("set_string_attribute", [](Owner &self, const NameArg &name, const std::string &value) { attribute_set_string(AttributesView{&self}, name, value); }, py::arg("name"), py::arg("value"));
	}

	// Trampolines for Classes with Python-Overridable Virtual Methods
	// https://pybind11.readthedocs.io/en/stable/advanced/classes.html#overriding-virtual-functions-in-python
	class PassTrampoline : public Pass {
	public:
		using Pass::Pass;

		void help() override {
			PYBIND11_OVERRIDE(void, Pass, help);
		}

		bool formatted_help() override {
			PYBIND11_OVERRIDE(bool, Pass, formatted_help);
		}

		void clear_flags() override {
			PYBIND11_OVERRIDE(void, Pass, clear_flags);
		}

		void execute(std::vector<std::string> args, RTLIL::Design *design) override {
			PYBIND11_OVERRIDE_PURE(
				void,
				Pass,
				execute,
				args,
				design
			);
		}

		void on_register() override {
			PYBIND11_OVERRIDE(void, Pass, on_register);
		}

		void on_shutdown() override {
			PYBIND11_OVERRIDE(void, Pass, on_shutdown);
		}

		bool replace_existing_pass() const override {
			PYBIND11_OVERRIDE(
				bool,
				Pass,
				replace_existing_pass
			);
		}
	};

	class MonitorTrampoline : public RTLIL::Monitor {
	public:
		using RTLIL::Monitor::Monitor;

		void notify_module_add(RTLIL::Module *module) override {
			PYBIND11_OVERRIDE(
				void,
				RTLIL::Monitor,
				notify_module_add,
				module
			);
		}

		void notify_module_del(RTLIL::Module *module) override {
			PYBIND11_OVERRIDE(
				void,
				RTLIL::Monitor,
				notify_module_del,
				module
			);
		}

		void notify_connect(
			RTLIL::Cell *cell,
			RTLIL::IdString port,
			const RTLIL::SigSpec &old_sig,
			const RTLIL::SigSpec &sig
		) override {
			PYBIND11_OVERRIDE(
				void,
				RTLIL::Monitor,
				notify_connect,
				cell,
				port,
				old_sig,
				sig
			);
		}

		void notify_connect(
			RTLIL::Module *module,
			const RTLIL::SigSig &sigsig
		) override {
			PYBIND11_OVERRIDE(
				void,
				RTLIL::Monitor,
				notify_connect,
				module,
				sigsig
			);
		}

		void notify_connect(
			RTLIL::Module *module,
			const std::vector<RTLIL::SigSig> &sigsig_vec
		) override {
			PYBIND11_OVERRIDE(
				void,
				RTLIL::Monitor,
				notify_connect,
				module,
				sigsig_vec
			);
		}

		void notify_blackout(
			RTLIL::Module *module
		) override {
			PYBIND11_OVERRIDE(
				void,
				RTLIL::Monitor,
				notify_blackout,
				module
			);
		}
	};

	PYBIND11_MODULE(libyosys, m) {
		// this code is run on import
		m.doc() = "python access to libyosys";

		if (!yosys_already_setup()) {
			logger().add_sink<ConsoleLogSink>();
			yosys_setup();

			// Cleanup
			m.add_object("_cleanup_handle", py::capsule([](){
				yosys_shutdown();
			}));
		}

		// Logging Methods
		m.def("log_header", [](Design *d, std::string s) { logger().formatted_header(d, "%s", s); });
		m.def("log", [](std::string s) { logger().formatted_string(LogSeverity::Info, LogSourceLocation{}, {}, "%s", s); });
		m.def("log_file_info", [](std::string file, int line, std::string s) { logger().formatted_string(LogSeverity::Info, LogSourceLocation(file,line), "Info: ", "%s", s); });
		m.def("log_warning", [](std::string s) { logger().formatted_warning(LogSourceLocation{}, "Warning: ", "%s", s); });
		m.def("log_warning_noprefix", [](std::string s) { logger().formatted_warning(LogSourceLocation{}, "", "%s", s); });
		m.def("log_file_warning", [](std::string file, int line, std::string s) { logger().formatted_warning(LogSourceLocation(file,line), "Warning: ", "%s", s); });
		m.def("log_error", [](std::string s) { logger().formatted_error(LogSourceLocation{}, "ERROR: ", "%s", s); });
		m.def("log_file_error", [](std::string file, int line, std::string s) { logger().formatted_error(LogSourceLocation(file,line), "ERROR: ", "%s", s); });

		// Namespace to host global objects
		auto global_variables = py::class_<Globals>(m, "Globals");

		// Trampoline Classes
		py::class_<Pass, pyosys::PassTrampoline, std::unique_ptr<Pass, py::nodelete>>(m, "Pass")
			.def(py::init([](std::string name, std::string short_help) {
				auto created = new pyosys::PassTrampoline(name, short_help);
				Pass::init_register();
				return created;
			}), py::arg("name"), py::arg("short_help"))
			.def("help", &Pass::help)
			.def("formatted_help", &Pass::formatted_help)
			.def("execute", &Pass::execute)
			.def("clear_flags", &Pass::clear_flags)
			.def("on_register", &Pass::on_register)
			.def("on_shutdown", &Pass::on_shutdown)
			.def("replace_existing_pass", &Pass::replace_existing_pass)
			.def("experimental", &Pass::experimental)
			.def("internal", &Pass::internal)
			.def("pre_execute", &Pass::pre_execute)
			.def("post_execute", &Pass::post_execute)
			.def("cmd_log_args", &Pass::cmd_log_args)
			.def("cmd_error", &Pass::cmd_error)
			.def("extra_args", &Pass::extra_args)
			.def("call", py::overload_cast<RTLIL::Design *,std::string>(&Pass::call))
			.def("call", py::overload_cast<RTLIL::Design *,std::vector<std::string>>(&Pass::call))
		;

		py::class_<RTLIL::Monitor, pyosys::MonitorTrampoline>(m, "Monitor")
			.def(py::init([]() {
				return new pyosys::MonitorTrampoline();
			}))
			.def("notify_module_add", &RTLIL::Monitor::notify_module_add)
			.def("notify_module_del", &RTLIL::Monitor::notify_module_del)
			.def(
				"notify_connect",
				py::overload_cast<
					RTLIL::Cell *,
					RTLIL::IdString,
					const RTLIL::SigSpec &,
					const RTLIL::SigSpec &
				>(&RTLIL::Monitor::notify_connect)
			)
			.def(
				"notify_connect",
				py::overload_cast<
					RTLIL::Module *,
					const RTLIL::SigSig &
				>(&RTLIL::Monitor::notify_connect)
			)
			.def(
				"notify_connect",
				py::overload_cast<
					RTLIL::Module *,
					const std::vector<RTLIL::SigSig> &
				>(&RTLIL::Monitor::notify_connect)
			)
			.def("notify_blackout", &RTLIL::Monitor::notify_blackout)
		;

		py::class_<PyName>(m, "IdString")
			.def("str", [](const PyName &n) { return name_str(live(n)); })
			.def("empty", [](const PyName &n) { return n.name.empty(); })
			.def("isPublic", [](const PyName &n) { return n.name.isPublic(); })
			.def("__str__", [](const PyName &n) { return name_str(live(n)); })
			.def("__repr__", [](const PyName &n) { return alive(n) ? name_repr(n.name) : std::string("<IdString of a deleted design>"); })
			.def("__hash__", [](const PyName &n) { return name_hash(live(n)); })
			.def("__eq__", [](const PyName &n, const NameArg &rhs) { return name_eq(live(n), rhs); })
			.def("__lt__", [](const PyName &a, const PyName &b) { return name_lt(live(a), live(b)); })
		;

		py::class_<SrcPool, std::unique_ptr<SrcPool, py::nodelete>>(m, "SrcPool")
			.def("add_parsed", &SrcPool::add_parsed, py::arg("text"))
			.def("merge", py::overload_cast<SrcRef, SrcRef>(&SrcPool::merge), py::arg("a"), py::arg("b"))
			.def("str", &SrcPool::str, py::arg("ref"))
			.def("locations", &src_location_strings, py::arg("ref"))
		;

		// Bind Opaque Containers
		bind_autogenerated_opaque_containers(m);

		// <!-- generated pymod-level code -->

		bind_view<NameMapView<RTLIL::Const>>(m, "NameConstView", true);
		bind_attributes_view(m);
		bind_view<NameMapView<RTLIL::SigSpec>>(m, "NameSigSpecView", false);
		bind_view<NameMapView<RTLIL::Module *>>(m, "NameModuleView", false);
		bind_view<NameMapView<RTLIL::Wire *>>(m, "NameWireView", false);
		bind_view<NameMapView<RTLIL::Cell *>>(m, "NameCellView", false);
		bind_view<NameMapView<RTLIL::Memory *>>(m, "NameMemoryView", false);
		bind_view<NameMapView<RTLIL::Process *>>(m, "NameProcessView", false);

		auto design_cls = py::reinterpret_borrow<py::class_<RTLIL::Design, std::shared_ptr<RTLIL::Design>>>(m.attr("Design"));
		def_name_dict<RTLIL::Design>(design_cls, "modules_", &RTLIL::Design::modules_, false);
		design_cls
			.def("id_add", &design_id_add, py::arg("name"))
			.def("id_find", &design_id_find, py::arg("name"))
			.def("str", &design_str, py::arg("name"))
			.def("src_pool", [](RTLIL::Design &self) -> SrcPool & { return src_pool(&self); }, py::return_value_policy::reference_internal);

		auto module_cls = py::reinterpret_borrow<py::class_<RTLIL::Module>>(m.attr("Module"));
		def_attributes<RTLIL::Module>(module_cls);
		def_name_dict<RTLIL::Module>(module_cls, "wires_", &RTLIL::Module::wires_, false);
		def_name_dict<RTLIL::Module>(module_cls, "cells_", &RTLIL::Module::cells_, false);
		def_name_dict<RTLIL::Module>(module_cls, "memories", &RTLIL::Module::memories, false);
		def_name_dict<RTLIL::Module>(module_cls, "processes", &RTLIL::Module::processes, false);
		def_name_dict<RTLIL::Module>(module_cls, "parameter_default_values", &RTLIL::Module::parameter_default_values, true);
		module_cls.def_property_readonly("ports", &module_ports);
		py::class_<SelectedMember>(m, "SelectedMember")
			.def_readonly("obj", &SelectedMember::obj)
			.def_readonly("name", &SelectedMember::name);
		module_cls.def("selected_members", &module_selected_members);

		auto cell_cls = py::reinterpret_borrow<py::class_<RTLIL::Cell>>(m.attr("Cell"));
		def_attributes<RTLIL::Cell>(cell_cls);
		def_name_dict<RTLIL::Cell>(cell_cls, "parameters", &RTLIL::Cell::parameters, true);
		def_name_dict<RTLIL::Cell>(cell_cls, "connections_", &RTLIL::Cell::connections_, false);

		auto wire_cls = py::reinterpret_borrow<py::class_<RTLIL::Wire>>(m.attr("Wire"));
		def_attributes<RTLIL::Wire>(wire_cls);
		auto memory_cls = py::reinterpret_borrow<py::class_<RTLIL::Memory>>(m.attr("Memory"));
		def_attributes<RTLIL::Memory>(memory_cls);
		auto process_cls = py::reinterpret_borrow<py::class_<RTLIL::Process>>(m.attr("Process"));
		def_attributes<RTLIL::Process>(process_cls);
		auto case_rule_cls = py::reinterpret_borrow<py::class_<RTLIL::CaseRule>>(m.attr("CaseRule"));
		def_attributes<RTLIL::CaseRule>(case_rule_cls);
		auto switch_rule_cls = py::reinterpret_borrow<py::class_<RTLIL::SwitchRule>>(m.attr("SwitchRule"));
		def_attributes<RTLIL::SwitchRule>(switch_rule_cls);
		py::reinterpret_borrow<py::class_<RTLIL::SyncAction>>(m.attr("SyncAction"))
			.def("__len__", [](const RTLIL::SyncAction &) { return 2; })
			.def("__iter__", [](const RTLIL::SyncAction &self) { return py::iter(py::make_tuple(self.lhs, self.rhs)); });
	};
};
