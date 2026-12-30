"""Independent integer replays and a small two-ended checkpoint test."""
from .closure_control_196 import CONTROL, iterate, summary
from .collatz_cuts import boundary, longer_control
from .first_depth import edges, realize, row, step


# The two even-width half-rows printed by two_ended.rs. Each symbol is a
# single base-19 digit, with a = 10 through i = 18.
HALVES = {
    462: (
        "2b171ba111a6504g8h1ab9a0531a820c02011beff6baf89ba8216742152bb4d60f1f1d19fg47"
        "0ag00f6a5ie6c74hg4b54ha0bff62271g4f9edga0280bfea1bec565agagbcfeb57589beaaeag"
        "6baa511c21g0f249gf45agifeah399ce5f1556602989i1555e4gebc84g16a4f1f66b609b0052"
        "1a1f2664h354haie5a465fg00hb9f1fbaifebd41aaa4g5b1706944f1596bfg2056300449fa5f"
        "eeg4fge6e0c47be45gf5bbi4c1624b1fh4915494i1bag0b9hb4de5g67251712799gce49be5e4"
        "49gea20f5f6465aec9a55ff21c4g0f1089f9a4g4c1f0ie673a9f65134gfef220c855geb09a05"
        "9h2gb9e46aa4chgb139fbb566002951g1c491a36faa60aec1c8e6b65b1i50ge84ihe"
    ),
    774: (
        "2b171ba111a6504g8h1ab9a0531a820c02011beff6baf89ba8216742152bb4d60f1f1d19fg47"
        "0ag00f6a5ie6c74hg4b54ha0bff62271g4f9edga0280bfea1bec565agagbcfeb57589beaaeag"
        "6baa511c21g0f249gf45agifeah399ce5f1556602989i1555e4gebc84g16a4f1f66b609b0052"
        "1a1f2664h354haie5a465fg00hb9f1fbaifebd41aaa4g5b1706944f1596bfg2056300449fa5f"
        "eeg4fge6e0c47be45gf5bbi4c1624b1fh4915494i1bag0b9hb4de5g67251712799gce49be5e4"
        "49gea20f5f6465aec9a55ff21c4g0f1089f9a4g4gdff050f00g05f5e44if5h0aa00aaf1debi5"
        "05g47b84iba50a4h24g69a4a1ied04hba5faa0bbe0ba61f1d1ae149ga324gh49ag6c4c9e11g5"
        "967249g4beeff9bii45ge9f8f1572b9d1ba006eie4e5ae4eie600ab1b71aaf5579215600030a"
        "e84g5f48aa06c4b499bb16653c64ga15g0a9g5b213c59g6069a50h016f0242027fg21fe76ffb"
        "dg9b1284660h09ig9e70514ieba99b71a50f16f2f6b01gfea4f14fa1f1c1c8a052baf5a99c1d"
        "bfggbb9hbb21gb4g51623g46a21ag5a66g56e5a6126b11a6bb56gf9b001fb5ga09i50ge84ihe"
    ),
}


def modified(n):
    p = row(iterate(CONTROL, 279))
    band = (12,) * n
    return p[:46] + band + p[46:-46] + band + p[-46:]


def history(n):
    half = tuple(int(s, 19) for s in HALVES[n])
    xs = [realize(half + half[::-1])]
    for _ in range(29):
        xs.append(step(xs[-1]))
    return xs


def verify_family():
    # In the case n=8, column 51 can be repeated through all 13 steps.
    x = realize(modified(8))
    for i in range(13):
        assert boundary(x, 51) == boundary(x, 52)
        assert row(x)[51] == (12 if i % 2 == 0 else 6)
        if i == 12:
            assert summary(x) == ((147, 88, 17, 1), True, 9, True)
        x = step(x)
    assert row(x)[51] == 6 and max(row(x)) == 9
    for n in HALVES:
        xs = history(n)
        assert row(xs[15]) == modified(n)
        assert xs[16] == step(realize(modified(n)))
        if n == 462:
            assert xs[16:28] == longer_control()[1:]
        assert summary(xs[27]) == ((131+2*n, 55, 17, 1), True, 9, True)
        assert all(max(row(x)) >= 10 for x in xs[:28])
        assert max(row(xs[28])) == 9
        assert all(str(x) != str(x)[::-1] for x in xs[1:29])
        assert str(xs[29]) == str(xs[29])[::-1]
        print('Width', len(row(xs[27])), 'checkpoint at 27, first palindrome at 29')


def predecessors(word, move):
    """Allow any inward continuation of the parent prefix."""
    start = (0, 0, 10) if move == 'S' else (0, 1, 1)
    paths = [((), start)]
    for i, q in enumerate(word):
        new = []
        for prefix, state in paths:
            for p, frame in edges(state, q):
                if i == 0 and p == 0:
                    continue
                new.append((prefix+(p,), frame))
        paths = new
    return {prefix for prefix, _ in paths}


def forward_step(prefix, bit):
    """Leave the carry entering the high side of the prefix unconstrained."""
    low, high = [], []
    carry = 0
    for p in prefix:
        carry, d = divmod(p + carry, 10)
        low.append(d)
    for p in reversed(prefix):
        bit, d = divmod(p + bit, 10)
        high.append(d)
    if bit:
        high.append(1)
    return ('G' if bit else 'S'), tuple(a+b for a, b in zip(low, reversed(high)))


def schedules(target):
    """At most four stays follow each growth before the next checkpoint."""
    active = {((15, b, c), '') for b in (2, 11) for c in range(19)}
    options = set()
    for _ in range(7):
        advanced = set()
        for p, w in active:
            for bit in (0, 1):
                g, q = forward_step(p, bit)
                if g == 'G':
                    advanced.add((q, w + g))
        active = set(advanced)
        for _ in range(4):
            following = set()
            for p, w in advanced:
                for bit in (0, 1):
                    g, q = forward_step(p, bit)
                    if g == 'S':
                        following.add((q, w + g))
            active.update(following)
            advanced = following
    for p, w in active:
        if p == target[:3]:
            options.add(w)
    return options


def reverse_prefix(target, word):
    words = {target}
    for move in reversed(word):
        words = {p for w in words for p in predecessors(w, move)}
        if not words:
            break
    return words


def seven_checkpoints():
    target = (17, 9, 9, 11, 9, 15, 9)
    assert row(history(774)[27])[:7] == target
    options = schedules(target)
    possible = {}
    for word in sorted(options):
        source = reverse_prefix(target, word)
        if source:
            possible[word] = {p[:2] for p in source}
    assert len(options) == 12
    assert possible == {'GSGSSGSGSSSGGSSSGSSS': {(15, 3), (15, 12)}}
    assert all(p[1] % 9 != 2 for starts in possible.values() for p in starts)
    shorter = reverse_prefix(target[:6], next(iter(possible)))
    assert any(p[0] == 15 and p[1] % 9 == 2 for p in shorter)
    actual = iterate(196, 4002)
    assert row(actual)[:2] == (15, 11)
    assert row(iterate(actual, 20))[:3] == (17, 9, 1)
    print('Three-pair schedules', len(options), 'seven-pair inverse survivors', possible)


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    verify_family()
    seven_checkpoints()


if __name__ == "__main__":
    check()
