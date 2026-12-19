from textwrap import dedent
from unittest import TestCase

from compare import Cut, Key
from label_replay import LabelMap, verdict


def _cut(body: str) -> Cut:
    return Cut(Key("fixture", "runtime", "G", "FunctionInlinerPass", "*"),
               dedent(body).strip().splitlines())


class LabelReplayTest(TestCase):
    def test_inliner_extends_the_fixed_bijection(self) -> None:
        before = _cut("""
            X	main
            F	main	0	-	-	-	-
            B	main
            I	invoke	0	lcallee
            I	stop	0
            F	callee	0	-	-	-	-
            B	callee
            I	jmp	0	lfinish
            B	finish
            I	phi	1	x	lcallee	n1
            I	offset	1	y	ldata	vx
            I	ret	0	vretpc
        """)
        labels = LabelMap.from_input(before)
        renamed = labels.rename(before, context=False)
        self.assertEqual(renamed, _cut("""
            X	main
            F	main	0	-	-	-	-
            B	$block0
            I	invoke	0	lcallee
            I	stop	0
            F	callee	0	-	-	-	-
            B	$block2
            I	jmp	0	l$block1
            B	$block1
            I	phi	1	x	l$block2	n1
            I	offset	1	y	ldata	vx
            I	ret	0	vretpc
        """))
        original_output = _cut("""
            X	main
            F	main	0	-	-	-	-
            B	main
            I	jmp	0	linl0_callee
            B	inl0_callee
            I	jmp	0	linl0_finish
            B	inl0_finish
            I	phi	1	inl0_x	linl0_callee	n1
            I	offset	1	inl0_y	ldata	vinl0_x
            I	jmp	0	linl0_inline_return0
            B	inl0_inline_return0
            I	stop	0
        """)
        renamed_output = _cut("""
            X	main
            F	main	0	-	-	-	-
            B	$block0
            I	jmp	0	linl0_$block2
            B	inl0_$block2
            I	jmp	0	linl0_$block1
            B	inl0_$block1
            I	phi	1	inl0_x	linl0_$block2	n1
            I	offset	1	inl0_y	ldata	vinl0_x
            I	jmp	0	linl0_inline_return0
            B	inl0_inline_return0
            I	stop	0
        """)
        self.assertEqual(verdict(labels, original_output, renamed_output, context=False), "extended")
        # Swapping the two clone identities must fail, even under alpha-equivalence.
        swapped = [row.replace("$block1", "$block_").replace("$block2", "$block1")
                   .replace("$block_", "$block2") for row in renamed_output.rows]
        self.assertEqual(verdict(labels, original_output, Cut(before.key, swapped), context=False),
                         "different")
