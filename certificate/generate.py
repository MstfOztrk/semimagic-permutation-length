"""Regenerate the Lean order-four certificates via a breadth-first search."""

import argparse
from collections import deque
from io import StringIO
from itertools import permutations
from pathlib import Path


def generate_words(perms):
    weights = [3**i for i in range(10)]
    generators = []
    for perm in perms:
        pattern = [int(perm[i] == j) for i in range(3) for j in range(3)] + [1]
        generators.extend([[coefficient * x for x in pattern] for coefficient in (1, 2)])

    predecessor = [None] * 3**10
    predecessor[0] = (0, 0)
    pending = deque([0])
    while pending:
        current = pending.popleft()
        digits = [current // weight % 3 for weight in weights]
        for index, generator in enumerate(generators, start=1):
            result = sum((x + y) % 3 * weight for x, y, weight in zip(digits, generator, weights))
            if predecessor[result] is None:
                predecessor[result] = (current, index)
                pending.append(result)

    words = []
    for code in range(3**9):
        current = code + 3**9  # The last digit is the common line sum, one.
        path = []
        while current:
            record = predecessor[current]
            if record is None:
                raise ValueError(f"No representation found for {code}")
            current, generator = record
            path.append(generator)
        if len(path) > 6:
            raise ValueError(f"Representation for {code} exceeds six terms")
        words.append(sum(generator * 64**i for i, generator in enumerate(path)))
    return words


def vector(entries):
    return "![" + ", ".join(map(str, entries)) + "]"


def join_blocks(start, stop):
    if start + 1 == stop:
        return f"block{start:03}"
    middle = (start + stop) // 2
    return f"(validBlock_join {join_blocks(start, middle)} {join_blocks(middle, stop)})"


def render_source(template, perms, words):
    maps = ",\n  ".join(
        "⟨" + vector(perm) + ", " + vector([perm.index(j) for j in range(4)])
        + ", by decide, by decide⟩"
        for perm in perms
    )
    permutation_source = "def perm4 : Fin 24 → Equiv.Perm (Fin 4) := ![\n  " + maps + "]\n\n"
    packed = sum(col << (8 * p + 2 * i) for p, perm in enumerate(perms) for i, col in enumerate(perm))
    blocks = StringIO()
    for block in range(243):
        start = block * 81
        chunk = words[start:start + 81]
        lines = ",\n  ".join(", ".join(map(str, chunk[i:i + 9])) for i in range(0, 81, 9))
        blocks.write(f"theorem block{block:03} : ValidBlock {start} 81 := by\n")
        blocks.write(f"  apply certifyBlock (words := [\n  {lines}]) <;> decide\n\n")

    return (
        template.replace("-- PERMUTATIONS", permutation_source)
        .replace("-- BLOCKS", blocks.getvalue())
        .replace("PACKED_PERMS", hex(packed))
        .replace("-- JOIN", f"theorem allBlocks : ValidBlock 0 19683 :=\n  {join_blocks(0, 243)}")
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="Path for a new generated Lean file")
    args = parser.parse_args()
    if args.output.exists():
        parser.error(f"Output already exists: {args.output}")
    perms = list(permutations(range(4)))
    template = Path(__file__).with_name("FourTemplate.lean").read_text(encoding="utf-8")
    source = render_source(template, perms, generate_words(perms))
    with args.output.open("x", encoding="utf-8", newline="\r\n") as out:
        out.write(source)


if __name__ == "__main__":
    main()
