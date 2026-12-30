"""A binary Mealy involution and a replay of its two-register simulation."""
from itertools import product


def binary(n, length):
    return ''.join(str((n >> i) & 1) for i in range(length))


def gate(w):
    if len(w) < 3 or w[0] == '1':
        return w
    z = w[:3]
    x = list(w[3:])
    flag = 1
    for i, sym in enumerate(x):
        v = int(sym)
        if z[1] == '0':
            if i % 5 == 1:
                x[i] = str(v ^ flag)
                flag &= v ^ int(z[2])
        else:
            if i % 5 == 1:
                flag = v
            if i % 5 == 2+int(z[2]):
                x[i] = str(v ^ flag)
    return (z[:2]+str(int(z[2]) ^ int(z[1] == '0')))+''.join(x)


def specification(w):
    if len(w) < 3 or w[0] == '1':
        return w
    h, data = w[:3], list(w[3:])
    if h in ('000', '001'):
        mask = ''.join(data[1::5])
        i = int(mask[::-1] or '0', 2)
        data[1::5] = binary(i+(1 if h == '000' else -1), len(mask))
        h = '001' if h == '000' else '000'
    else:
        offset = {'010': 2, '011': 3}[h]
        for j in range(offset, len(data), 5):
            if data[j-offset+1] == '1':
                data[j] = '0' if data[j] == '1' else '1'
    return h+''.join(data)


def step(w, u, use_gate=False):
    assert w and len(u) <= 2
    v = u+(gate(w[1:]) if use_gate else w[1:])
    assert v.endswith('1')
    return v


def replace_guard(w, u):
    assert w[0] == '1' and u
    w = step(w, u[-1])
    for b in u[-2::-1]:
        w = step(w, b+w[0])
    return w


def act(w, h):
    original = w[1:]
    assert original
    w = step(replace_guard(w, '1'+h), '', True)
    for _ in range(3):
        w = step(w, '')
    w = step(w, '1'+w[0])
    assert w == '1'+specification(h+original)[3:]
    return w


def decode(w):
    assert w.startswith('1') and (len(w)-1) % 5 == 0
    length = (len(w)-1)//5
    assert w[1::5] == w[5::5] == '1'*length
    return [w[3::5].count('1'), w[4::5].count('1')]


def instruction(w, i, inc):
    counts = decode(w)
    if inc:
        return replace_guard(w, '1'+('10101', '10011')[i]), True, 0
    if not counts[i]:
        return w, False, 0
    k = 0
    while True:
        m = w[2::5]
        assert k < (1 << len(m))
        if m.count('1') == 1 and w[3+i::5][m.index('1')] == '1':
            return act(w, ('010', '011')[i]), True, k
        w = act(w, '000')
        k += 1


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions')
    raw = calls = longest = 0
    for length in range(16):
        for n in range(1 << length):
            w = binary(n, length)
            assert gate(w) == specification(w)
            assert gate(gate(w)) == w
            raw += 1
    for length in range(1, 11):
        x = '10001'*length
        seen = set()
        for _ in range(1 << length):
            assert x not in seen
            seen.add(x)
            x = gate('000'+x)[3:]
        assert x == '10001'*length
    for length in range(5):
        for payload in product(range(8), repeat=length):
            w = '1'+''.join('1'+binary(v, 3)+'1' for v in payload)
            for i, inc in product((0, 1), repeat=2):
                counts = decode(w)
                y, success, k = instruction(w, i, inc)
                assert success == (inc or counts[i] > 0)
                counts[i] += 1 if inc else -int(success)
                assert decode(y) == counts
                calls += 1
                longest = max(longest, k)
    assert (raw, calls, longest) == (65535, 18724, 15)
    print('Verified involution on', raw, 'words and', calls,
          'register updates. Longest mask search:', longest)


if __name__ == '__main__':
    main()
