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
#include "kernel/attributes.h"

#include "pyosys/hashlib.h"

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

	template<typename Value>
	struct NameMapView {
		using Map = dict<RTLIL::IdString, Value>;
		RTLIL::Design *design;
		Map *map;

		static constexpr py::return_value_policy policy =
			std::is_pointer_v<Value> ? py::return_value_policy::reference : py::return_value_policy::copy;

		typename Map::iterator find(const NameArg &name) const { return map->find(resolve_name(twine_pool(design), name, false)); }

		typename Map::iterator at(const NameArg &name) const
		{
			auto it = find(name);
			if (it == map->end())
				throw py::key_error(name.is_text ? name.text : name_repr(name.name));
			return it;
		}

		py::list keys() const
		{
			py::list out;
			for (auto &entry : *map)
				out.append(py::cast(PyName(design, entry.first)));
			return out;
		}

		py::list values() const
		{
			py::list out;
			for (auto &entry : *map)
				out.append(py::cast(entry.second, policy));
			return out;
		}

		py::list items() const
		{
			py::list out;
			for (auto &entry : *map)
				out.append(py::make_tuple(PyName(design, entry.first), py::cast(entry.second, policy)));
			return out;
		}

		void assign(py::handle source)
		{
			Map fresh;
			py::object pairs = py::hasattr(source, "items") ? source.attr("items")() : py::reinterpret_borrow<py::object>(source);
			for (py::handle pair : pairs) {
				py::tuple kv = py::reinterpret_borrow<py::tuple>(pair);
				fresh[resolve_name(twine_pool(design), kv[0].cast<NameArg>(), true)] = kv[1].cast<Value>();
			}
			*map = std::move(fresh);
		}
	};

	template<typename Value>
	static void bind_name_map_view(py::module &m, const char *name, bool writable)
	{
		using View = NameMapView<Value>;
		auto cls = py::class_<View>(m, name)
			.def("__getitem__", [](const View &v, const NameArg &key) { return py::cast(v.at(key)->second, View::policy); })
			.def("get", [](const View &v, const NameArg &key, py::object fallback) {
				auto it = v.find(key);
				return it == v.map->end() ? fallback : py::cast(it->second, View::policy);
			}, py::arg("name"), py::arg("default") = py::none())
			.def("__contains__", [](const View &v, const NameArg &key) { return v.find(key) != v.map->end(); })
			.def("__contains__", [](const View &, py::object) { return false; })
			.def("__len__", [](const View &v) { return v.map->size(); })
			.def("__iter__", [](const View &v) { return py::iter(v.keys()); })
			.def("keys", &View::keys)
			.def("values", &View::values)
			.def("items", &View::items)
			.def("__repr__", [](const View &v) { return "<" + std::string(py::str(py::dict(v.items()))) + ">"; });
		if (writable)
			cls.def("__setitem__", [](View &v, const NameArg &key, const Value &value) { (*v.map)[resolve_name(twine_pool(v.design), key, true)] = value; })
				.def("__delitem__", [](View &v, const NameArg &key) { v.map->erase(v.at(key)); });
	}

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
			cls.def_property(name, getter, [member](Owner &self, py::object source) { name_view(self, self.*member).assign(source); });
		else
			cls.def_property_readonly(name, getter);
	}

	struct AttributesView {
		AttrTarget target;

		RTLIL::IdString name(const NameArg &arg, bool create) const { return resolve_name(twine_pool(target.owner->design), arg, create); }
		AttrSource source() const { return {target.owner, target.object}; }

		RTLIL::Const at(const NameArg &arg) const
		{
			std::optional<RTLIL::Const> value = export_attribute(source(), name(arg, false));
			if (!value)
				throw py::key_error(arg.is_text ? arg.text : name_repr(arg.name));
			return *value;
		}

		py::list keys() const
		{
			py::list out;
			for (auto &[id, value] : ExportedAttributes(source()))
				out.append(py::cast(PyName(target.owner->design, id)));
			return out;
		}

		py::list values() const
		{
			py::list out;
			for (auto &[id, value] : ExportedAttributes(source()))
				out.append(py::cast(value));
			return out;
		}

		py::list items() const
		{
			py::list out;
			for (auto &[id, value] : ExportedAttributes(source()))
				out.append(py::make_tuple(PyName(target.owner->design, id), py::cast(value)));
			return out;
		}

		void assign(py::handle source)
		{
			dict<RTLIL::IdString, RTLIL::Const> fresh;
			py::object pairs = py::hasattr(source, "items") ? source.attr("items")() : py::reinterpret_borrow<py::object>(source);
			for (py::handle pair : pairs) {
				py::tuple kv = py::reinterpret_borrow<py::tuple>(pair);
				fresh[name(kv[0].cast<NameArg>(), true)] = kv[1].cast<RTLIL::Const>();
			}
			import_attributes(target, std::move(fresh));
		}
	};

	static void bind_attributes_view(py::module &m)
	{
		using View = AttributesView;
		py::class_<View>(m, "AttributesView")
			.def("__getitem__", &View::at)
			.def("get", [](const View &v, const NameArg &key, py::object fallback) {
				std::optional<RTLIL::Const> value = export_attribute(v.source(), v.name(key, false));
				return value ? py::cast(*value) : fallback;
			}, py::arg("name"), py::arg("default") = py::none())
			.def("__contains__", [](const View &v, const NameArg &key) { return export_attribute(v.source(), v.name(key, false)).has_value(); })
			.def("__contains__", [](const View &, py::object) { return false; })
			.def("__len__", [](const View &v) { return ExportedAttributes(v.source()).size(); })
			.def("__iter__", [](const View &v) { return py::iter(v.keys()); })
			.def("keys", &View::keys)
			.def("values", &View::values)
			.def("items", &View::items)
			.def("__repr__", [](const View &v) { return "<" + std::string(py::str(py::dict(v.items()))) + ">"; })
			.def("__setitem__", [](View &v, const NameArg &key, const RTLIL::Const &value) { import_attribute(v.target, v.name(key, true), value); })
			.def("__delitem__", [](View &v, const NameArg &key) {
				v.at(key);
				remove_attribute(v.target, v.name(key, false));
			});
	}

	template<typename Owner, typename PyClass>
	static void def_attributes_view(PyClass &&cls)
	{
		cls.def_property("attributes", [](Owner &self) { return AttributesView{&self}; }, [](Owner &self, py::object source) { AttributesView{&self}.assign(source); });
	}

	template<typename Owner, typename PyClass>
	static void def_attribute_helpers(PyClass &&cls)
	{
		cls.def("has_attribute", [](Owner &self, const NameArg &name) {
			return export_attribute(&self, resolve_name(self, name, false)).has_value();
		}, py::arg("name"));
		cls.def("get_bool_attribute", [](Owner &self, const NameArg &name) {
			std::optional<RTLIL::Const> value = export_attribute(&self, resolve_name(self, name, false));
			return value && value->as_bool();
		}, py::arg("name"));
		cls.def("set_bool_attribute", [](Owner &self, const NameArg &name, bool value) {
			if (value)
				import_attribute(&self, resolve_name(self, name, true), RTLIL::Const(1));
			else
				remove_attribute(&self, resolve_name(self, name, false));
		}, py::arg("name"), py::arg("value") = true);
		cls.def("get_string_attribute", [](Owner &self, const NameArg &name) {
			std::optional<RTLIL::Const> value = export_attribute(&self, resolve_name(self, name, false));
			return value ? value->decode_string() : std::string();
		}, py::arg("name"));
		cls.def("set_string_attribute", [](Owner &self, const NameArg &name, const std::string &value) {
			if (value.empty())
				remove_attribute(&self, resolve_name(self, name, false));
			else
				import_attribute(&self, resolve_name(self, name, true), RTLIL::Const(value));
		}, py::arg("name"), py::arg("value"));
		cls.def("get_strpool_attribute", [](Owner &self, const NameArg &name) {
			pool<std::string> data;
			if (std::optional<RTLIL::Const> value = export_attribute(&self, resolve_name(self, name, false)))
				for (auto &token : split_tokens(value->decode_string(), "|"))
					data.insert(token);
			return data;
		}, py::arg("name"));
		cls.def("get_intvec_attribute", [](Owner &self, const NameArg &name) {
			std::vector<int> data;
			if (std::optional<RTLIL::Const> value = export_attribute(&self, resolve_name(self, name, false)))
				for (auto &token : split_tokens(value->decode_string()))
					data.push_back(std::stoi(token));
			return data;
		}, py::arg("name"));
		cls.def("set_intvec_attribute", [](Owner &self, const NameArg &name, const std::vector<int> &data) {
			std::string text;
			for (int i : data)
				text += (text.empty() ? "" : " ") + std::to_string(i);
			import_attribute(&self, resolve_name(self, name, true), RTLIL::Const(text));
		}, py::arg("name"), py::arg("data"));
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

		bind_name_map_view<RTLIL::Const>(m, "NameConstView", true);
		bind_attributes_view(m);
		bind_name_map_view<RTLIL::SigSpec>(m, "NameSigSpecView", false);
		bind_name_map_view<RTLIL::Module *>(m, "NameModuleView", false);
		bind_name_map_view<RTLIL::Wire *>(m, "NameWireView", false);
		bind_name_map_view<RTLIL::Cell *>(m, "NameCellView", false);
		bind_name_map_view<RTLIL::Memory *>(m, "NameMemoryView", false);
		bind_name_map_view<RTLIL::Process *>(m, "NameProcessView", false);

		auto design_cls = py::reinterpret_borrow<py::class_<RTLIL::Design, std::shared_ptr<RTLIL::Design>>>(m.attr("Design"));
		def_name_dict<RTLIL::Design>(design_cls, "modules_", &RTLIL::Design::modules_, false);
		design_cls
			.def("id_add", &design_id_add, py::arg("name"))
			.def("id_find", &design_id_find, py::arg("name"))
			.def("str", &design_str, py::arg("name"))
			.def("srcs", py::overload_cast<>(&RTLIL::Design::srcs), py::return_value_policy::reference_internal);

		auto module_cls = py::reinterpret_borrow<py::class_<RTLIL::Module>>(m.attr("Module"));
		def_attributes_view<RTLIL::Module>(module_cls);
		def_attribute_helpers<RTLIL::Module>(module_cls);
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
		module_cls.def("srcs", &RTLIL::Module::srcs, py::return_value_policy::reference_internal);

		auto cell_cls = py::reinterpret_borrow<py::class_<RTLIL::Cell>>(m.attr("Cell"));
		def_attributes_view<RTLIL::Cell>(cell_cls);
		def_attribute_helpers<RTLIL::Cell>(cell_cls);
		def_name_dict<RTLIL::Cell>(cell_cls, "parameters", &RTLIL::Cell::parameters, true);
		def_name_dict<RTLIL::Cell>(cell_cls, "connections_", &RTLIL::Cell::connections_, false);
		cell_cls.def("srcs", &RTLIL::Cell::srcs, py::return_value_policy::reference_internal);

		auto wire_cls = py::reinterpret_borrow<py::class_<RTLIL::Wire>>(m.attr("Wire"));
		def_attributes_view<RTLIL::Wire>(wire_cls);
		def_attribute_helpers<RTLIL::Wire>(wire_cls);
		wire_cls.def("srcs", &RTLIL::Wire::srcs, py::return_value_policy::reference_internal);
		auto memory_cls = py::reinterpret_borrow<py::class_<RTLIL::Memory>>(m.attr("Memory"));
		def_attributes_view<RTLIL::Memory>(memory_cls);
		def_attribute_helpers<RTLIL::Memory>(memory_cls);
		memory_cls.def("srcs", &RTLIL::Memory::srcs, py::return_value_policy::reference_internal);
		auto process_cls = py::reinterpret_borrow<py::class_<RTLIL::Process>>(m.attr("Process"));
		def_attributes_view<RTLIL::Process>(process_cls);
		def_attribute_helpers<RTLIL::Process>(process_cls);
		process_cls.def("srcs", &RTLIL::Process::srcs, py::return_value_policy::reference_internal);
		auto case_rule_cls = py::reinterpret_borrow<py::class_<RTLIL::CaseRule>>(m.attr("CaseRule"));
		def_attributes_view<RTLIL::CaseRule>(case_rule_cls);
		def_attribute_helpers<RTLIL::CaseRule>(case_rule_cls);
		auto switch_rule_cls = py::reinterpret_borrow<py::class_<RTLIL::SwitchRule>>(m.attr("SwitchRule"));
		def_attributes_view<RTLIL::SwitchRule>(switch_rule_cls);
		def_attribute_helpers<RTLIL::SwitchRule>(switch_rule_cls);
	};
};
