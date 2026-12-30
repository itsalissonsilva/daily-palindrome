"""Read immutable search tables and generate a private binary input and controls."""
import hashlib
import json
from pathlib import Path
import struct
import sys

from .mixed_seam import finite_prefix, cap, internal, exposed, stay, requirement
from .seam_linear import TILE
from .return_csp import CACHE, ROOT

TMP = ROOT / ".tmp"


def prepare(long_clocks=False):
    raw = (TMP / 'our_lattice.json').read_bytes()
    report = json.loads((ROOT/'research/return_results.json').read_text())
    assert hashlib.sha256(raw).hexdigest() == report["lattice_sha256"]
    left = (CACHE/'leftcore11.bin').read_bytes()
    assert hashlib.sha256(left).hexdigest() == '2aca17995327ce5b9e217211bd73b897f1e89520073c35b6dd8c889094da051d'
    layers = json.loads(raw)['layers']
    assert [len(set(layer)) for layer in layers] == report["widths"]
    path = TMP/'multi_input.bin'
    if long_clocks:
        report = json.loads((TMP/'multi_clocks.json').read_text())
        phase = layers[:4]+[[19**10-1-x for x in v] for v in layers[:4]]
        assert report['phases']==list(map(len,phase))
        layers = [phase[r%8] for r in range(25)]
        path = TMP/'long_clock'/'.tmp'/'multi_input.bin'
        path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('wb') as f:
        f.write(left)
        for layer in layers:
            f.write(struct.pack('<I',len(layer)))
            f.write(struct.pack(f'<{len(layer)}Q',*sorted(layer)))
    if long_clocks:
        return
    a = finite_prefix(1)
    initial = a
    with (TMP/'multi_control.bin').open('wb') as f:
        f.write(bytes(a))
        for t in range(24):
            h, _, _ = requirement(t)
            b = stay([8]+internal(a)+[exposed(a[-1])],0,h)[0]
            a = cap(a,t)
            f.write(bytes(b+a))
    assert a[-24:] == TILE*2 and a[:-24] != initial


if __name__ == '__main__':
    assert sys.argv[1:] in ([],['long'])
    prepare(sys.argv[1:]==['long'])
