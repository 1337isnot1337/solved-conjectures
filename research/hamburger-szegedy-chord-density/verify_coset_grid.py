"""Verify the finite grid witness recorded in COSET-FAMILIES.md."""

from pathlib import Path


def main():
    page = Path(__file__).with_name("COSET-FAMILIES.md").read_text()
    block = page.split("```text\n", 1)[1].split("\n```", 1)[0]
    steps = "".join(block.splitlines())
    assert len(steps) == 256 and set(steps) <= set("123")

    word = [0] * 4
    words = set()
    lines = set()
    for step in steps:
        label = tuple(word)
        axis = sum(word) % 4
        line = (axis, label[:axis] + label[axis + 1 :])
        assert label not in words and line not in lines
        words.add(label)
        lines.add(line)
        word[axis] = (word[axis] + int(step)) % 4
    assert word == [0] * 4 and len(words) == len(lines) == 256

    edges = sum(
        (axis, label[:axis] + label[axis + 1 :]) in lines
        for label in words
        for axis in range(4)
    )
    length = len(words) + len(lines)
    assert edges - length == length == 512
    print(f"Verified {length} cycle vertices and {edges - length} chords.")


if __name__ == "__main__":
    main()
