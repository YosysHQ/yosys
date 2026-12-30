#ifndef YOSYS_ATTRIBUTES_STORAGE_H
#define YOSYS_ATTRIBUTES_STORAGE_H

namespace RTLIL {
	inline constexpr IdString specialized_attributes[] = {ID::src};
	constexpr bool is_specialized_attribute(IdString id) { return std::ranges::find(specialized_attributes, id) != std::end(specialized_attributes); }

	void attribute_not_stored_in_dictionary();

	template<typename T>
	concept RuntimeAttributeName = std::convertible_to<T, IdString> && !std::is_const_v<std::remove_reference_t<T>>;

	struct ConstantPlainAttributeName
	{
		IdString id;
		consteval ConstantPlainAttributeName(const IdString &name) :
			id(name) // Accepts only constids like ID::keep. See docs/source/yosys_internals/attributes.rst
		{
			if (is_specialized_attribute(id))
				attribute_not_stored_in_dictionary(); // See docs/source/yosys_internals/attributes.rst
		}

		template<RuntimeAttributeName Name>
		[[deprecated("Error-prone. See docs/source/yosys_internals/attributes.rst")]]
		ConstantPlainAttributeName(Name &&name) : id(name) { log_assert(!is_specialized_attribute(id)); }
	};
}

struct RTLIL::SpecializedAttributes
{
	SrcRef get_src() const { return src_; }
	void set_src(SrcRef ref) { src_ = ref; }
	bool has_src() const { return src_ != SrcRef::Null; }
	void clear() { src_ = SrcRef::Null; }

protected:
	bool has_any() const { return has_src(); }

private:
	SrcRef src_ = SrcRef::Null;
};

struct RTLIL::Attributes : RTLIL::SpecializedAttributes
{
	using Dict = hashlib::dict<RTLIL::IdString, RTLIL::Const>;
	using iterator = Dict::iterator;
	using const_iterator = Dict::const_iterator;

	Attributes() = default;
	Attributes(const Attributes &) = default;
	Attributes(Attributes &&) = default;
	[[deprecated("Use import_attributes or copy_attributes.")]]
	Attributes &operator=(Dict entries) { entries_ = std::move(entries); return *this; }

	RTLIL::Const &operator[](ConstantPlainAttributeName name) { return entries_[name.id]; }
	RTLIL::Const &at(ConstantPlainAttributeName name) { return entries_.at(name.id); }
	const RTLIL::Const &at(ConstantPlainAttributeName name) const { return entries_.at(name.id); }
	const RTLIL::Const &at(ConstantPlainAttributeName name, const RTLIL::Const &defval) const { return entries_.at(name.id, defval); }
	std::pair<iterator, bool> emplace(ConstantPlainAttributeName name, RTLIL::Const value) { return entries_.emplace(name.id, std::move(value)); }
	int erase(ConstantPlainAttributeName name) { return entries_.erase(name.id); }
	bool has(RTLIL::IdString name) const { return name == ID::src ? has_src() : entries_.count(name) != 0; }
	bool has_any() const { return !entries_.empty() || SpecializedAttributes::has_any(); }

	void set_bool(ConstantPlainAttributeName name, bool value = true);
	bool get_bool(ConstantPlainAttributeName name) const;
	void set_string(ConstantPlainAttributeName name, std::string value);
	std::string get_string(ConstantPlainAttributeName name) const;
	pool<std::string> get_strpool(ConstantPlainAttributeName name) const;
	void set_hdlname(const std::vector<std::string> &hierarchy);
	std::vector<std::string> get_hdlname() const;
	void set_intvec(ConstantPlainAttributeName name, const std::vector<int> &data);
	std::vector<int> get_intvec(ConstantPlainAttributeName name) const;

	void clear() { entries_.clear(); SpecializedAttributes::clear(); }

	// legacy, plain attributes only
	int count(ConstantPlainAttributeName name) const { return entries_.count(name.id); }
	iterator find(ConstantPlainAttributeName name) { return entries_.find(name.id); }
	const_iterator find(ConstantPlainAttributeName name) const { return entries_.find(name.id); }
	iterator erase(iterator it) { return entries_.erase(it); }
	[[deprecated("Use emplace with a constant name like ID::keep, or import_attribute for a name held in a variable.")]]
	std::pair<iterator, bool> insert(const std::pair<RTLIL::IdString, RTLIL::Const> &entry) { log_assert(!is_specialized_attribute(entry.first)); return entries_.insert(entry); }
	iterator begin() { return entries_.begin(); }
	iterator end() { return entries_.end(); }
	const_iterator begin() const { return entries_.begin(); }
	const_iterator end() const { return entries_.end(); }
	auto rbegin() const { return entries_.rbegin(); }
	auto rend() const { return entries_.rend(); }
	bool empty() const { return entries_.empty(); }
	int size() const { return entries_.size(); }

private:
	friend struct AttrObject;
	friend Dict &plain_attribute_dict(Attributes &attributes) { return attributes.entries_; }
	friend const Dict &plain_attribute_dict(const Attributes &attributes) { return attributes.entries_; }

	Attributes &operator=(const Attributes &) = default;
	Attributes &operator=(Attributes &&) = default;

	Dict entries_;
};

#endif
