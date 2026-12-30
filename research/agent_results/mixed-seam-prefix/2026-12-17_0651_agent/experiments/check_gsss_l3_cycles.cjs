"use strict";
const fs = require("fs");
const path = require("path");
const src = fs.readFileSync(path.join(__dirname, "exhaustive_non_gs_waves_and_audit.cjs"), "utf8");
const body = src.replace('"use strict";', "").slice(0, src.replace('"use strict";', "").indexOf("function main()"));
const runner = new Function("require", "__dirname", body + `
  let A = buildPhys1("GSSS", [10,1,2,5]);
  for (let K=2; K<=6; K++) A = growPhys(A, "GSSS");
  const A7 = growPhys(A, "GSSS");
  console.log("phys6 edges=", A.map(g=>g.length), "phys7 edges=", A7.map(g=>g.length));
  for (const tile of [[0,2,16], [2,18,16]]) {
    const steps = []; let cur = tile.slice();
    for (let t=0; t<4; t++) { const s = oneStepRing(cur, "GSSS"[t]==="G"); steps.push(s); cur = s.nxt; }
    for (let pin=0; pin<3; pin++) {
      const jNext = (pin+1)%3;
      let G = steps.map(st => [[0, 0, encLabel(st.isG, st.isG ? st.hi[pin] : 0, st.f[pin], st.b[jNext])]]);
      for (let d=0; d<=10; d++) {
        if (d >= 7) {
          let max6 = 0, max7 = 0;
          for (const lim of [8, 12, 16, 24, 48, 100, 400]) {
            if (meetStep(G, A, 0, lim)) max6 = lim; else break;
          }
          if (max6 >= 16) {
            for (const lim of [8, 12, 16, 24, 48, 100, 400]) {
              if (meetStep(G, A7, 0, lim)) max7 = lim; else break;
            }
          }
          if (max6 > 0) console.log(JSON.stringify(tile), "pin="+pin, "d="+d, "max6="+max6, "max7="+max7);
        }
        if (d < 10) {
          const nG = expandStep(G, 35000);
          if (!nG) { console.log(JSON.stringify(tile), "pin="+pin, "capped at d="+(d+1)); break; }
          G = mergeStep(nG);
        }
      }
    }
  }
`);
runner(require, __dirname);
