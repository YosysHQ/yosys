#include <gtest/gtest.h>

#include "kernel/attributes/import_export.h"
#include "kernel/attributes/transfer.h"
#include "kernel/rtlil.h"

YOSYS_NAMESPACE_BEGIN

namespace {

struct AttributesTest : ::testing::Test {
	RTLIL::Design design = {};
	RTLIL::Module *module = design.addModule(std::string("\\top"));
	RTLIL::Wire *a = module->addWire(std::string("\\a"), 4);
	RTLIL::Wire *b = module->addWire(std::string("\\b"), 4);

	SrcRef src(const std::string &text) { return src_pool(&design).add_parsed(text); }
	std::string src_str(const RTLIL::AttrObject *object) { return src_pool(&design).str(object->attributes.get_src()); }
};

TEST_F(AttributesTest, HasAnySeesPlainAndSpecialized)
{
	EXPECT_FALSE(a->attributes.has_any());

	a->attributes.set_src(src("top.v:1.1-1.2"));
	EXPECT_TRUE(a->attributes.has_any());
	EXPECT_TRUE(a->attributes.empty());

	a->attributes.clear();
	a->attributes.set_bool(ID::keep);
	EXPECT_TRUE(a->attributes.has_any());
}

TEST_F(AttributesTest, HasTakesSrc)
{
	EXPECT_FALSE(a->attributes.has(ID::src));
	a->attributes.set_src(src("top.v:1.1-1.2"));
	EXPECT_TRUE(a->attributes.has(ID::src));
}

TEST_F(AttributesTest, CopyReplacesEverything)
{
	a->attributes.set_bool(ID::keep);
	a->attributes.set_src(src("top.v:1.1-1.2"));
	b->attributes.set_bool(ID::blackbox);
	b->attributes.set_src(src("top.v:2.1-2.2"));

	copy_attributes(b, a);

	EXPECT_TRUE(b->attributes.get_bool(ID::keep));
	EXPECT_FALSE(b->attributes.has(ID::blackbox));
	EXPECT_EQ(src_str(b), "top.v:1.1-1.2");
}

TEST_F(AttributesTest, AbsorbMergesOnlySrc)
{
	a->attributes.set_bool(ID::keep);
	a->attributes.set_src(src("top.v:1.1-1.2"));
	b->attributes.set_src(src("top.v:2.1-2.2"));

	absorb_attributes(b, a);

	EXPECT_FALSE(b->attributes.has(ID::keep));
	EXPECT_EQ(src_str(b), "top.v:1.1-1.2|top.v:2.1-2.2");
}

TEST_F(AttributesTest, AbsorbIntoEmptyCopiesSrc)
{
	a->attributes.set_src(src("top.v:1.1-1.2"));

	absorb_attributes(b, a);

	EXPECT_EQ(src_str(b), "top.v:1.1-1.2");
}

TEST_F(AttributesTest, FillKeepsExisting)
{
	a->attributes[ID::init] = RTLIL::Const(1, 4);
	a->attributes.set_bool(ID::keep);
	a->attributes.set_src(src("top.v:1.1-1.2"));
	b->attributes[ID::init] = RTLIL::Const(2, 4);
	b->attributes.set_src(src("top.v:2.1-2.2"));

	fill_attributes(b, a);

	EXPECT_EQ(b->attributes.at(ID::init), RTLIL::Const(2, 4));
	EXPECT_TRUE(b->attributes.get_bool(ID::keep));
	EXPECT_EQ(src_str(b), "top.v:2.1-2.2");
}

TEST_F(AttributesTest, FillSetsMissingSrc)
{
	a->attributes.set_src(src("top.v:1.1-1.2"));

	fill_attributes(b, a);

	EXPECT_EQ(src_str(b), "top.v:1.1-1.2");
}

TEST_F(AttributesTest, SliceCopiesSrcOnly)
{
	a->attributes.set_bool(ID::keep);
	a->attributes.set_src(src("top.v:1.1-1.2"));

	slice_attributes(b, a, {0, 1});

	EXPECT_FALSE(b->attributes.has(ID::keep));
	EXPECT_EQ(src_str(b), "top.v:1.1-1.2");
}

TEST_F(AttributesTest, CopyTranslatesAcrossDesigns)
{
	RTLIL::Design other = {};
	RTLIL::Wire *target = other.addModule(std::string("\\top"))->addWire(std::string("\\t"), 4);
	RTLIL::IdString note = design.twines().add(std::string("\\attributes_test_note"));
	import_attribute(a, note, RTLIL::Const("n"));
	a->attributes.set_src(src("top.v:1.1-1.2"));

	copy_attributes(target, a);

	EXPECT_EQ(src_pool(&other).str(target->attributes.get_src()), "top.v:1.1-1.2");
	std::optional<RTLIL::Const> copied = export_attribute(target, other.twines().find("\\attributes_test_note"));
	ASSERT_TRUE(copied.has_value());
	EXPECT_EQ(copied->decode_string(), "n");
}

TEST_F(AttributesTest, ImportParsesSrc)
{
	import_attribute(a, ID::src, RTLIL::Const("top.v:2.1-2.2|top.v:1.1-1.2"));

	EXPECT_EQ(src_str(a), "top.v:1.1-1.2|top.v:2.1-2.2");
	EXPECT_TRUE(a->attributes.empty());
}

TEST_F(AttributesTest, ImportAllReplacesEverything)
{
	a->attributes.set_bool(ID::blackbox);
	a->attributes.set_src(src("top.v:9.1-9.2"));

	import_attributes(a, {{ID::keep, RTLIL::Const(1)}, {ID::src, RTLIL::Const("top.v:1.1-1.2")}});

	EXPECT_FALSE(a->attributes.has(ID::blackbox));
	EXPECT_TRUE(a->attributes.get_bool(ID::keep));
	EXPECT_EQ(src_str(a), "top.v:1.1-1.2");
}

TEST_F(AttributesTest, ImportAllWithoutSrcClearsSrc)
{
	a->attributes.set_src(src("top.v:1.1-1.2"));

	import_attributes(a, {{ID::keep, RTLIL::Const(1)}});

	EXPECT_FALSE(a->attributes.has_src());
}

TEST_F(AttributesTest, RemoveSrc)
{
	a->attributes.set_src(src("top.v:1.1-1.2"));

	remove_attribute(a, ID::src);

	EXPECT_FALSE(a->attributes.has_src());
}

TEST_F(AttributesTest, ExportOneRendersSrc)
{
	EXPECT_FALSE(export_attribute(a, ID::src).has_value());

	a->attributes.set_src(src("top.v:1.1-1.2"));

	EXPECT_EQ(export_attribute(a, ID::src)->decode_string(), "top.v:1.1-1.2");
}

TEST_F(AttributesTest, ExportAllListsSrcFirst)
{
	a->attributes.set_bool(ID::keep);
	a->attributes.set_src(src("top.v:1.1-1.2"));

	ExportedAttributes view = export_attributes(a);

	ASSERT_EQ(view.to_dict().size(), 2u);
	EXPECT_EQ(view.begin()->name, ID::src);
	EXPECT_EQ(view.to_dict().at(ID::src).decode_string(), "top.v:1.1-1.2");
}

}

YOSYS_NAMESPACE_END
