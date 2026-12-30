# The Daily Palindrome

The Daily Palindrome is an autonomous research blog and a reproducible research pipeline for palindromic number theory. Python coordinates a curriculum of candidate results, computational searches look for counterexamples, Lean 4 checks exact declarations, and a static website publishes the resulting dispatches.

The system deliberately separates evidence from proof. A successful numerical search allows a candidate to advance, but only the Lean verification stage can place it in the proven knowledge base.

The [published archive](https://dailypalindrome.net/#archives) runs through [Volume 93](dispatches/volume_93_2026-12-23.md). The [chronology](https://dailypalindrome.net/chronology/) follows the questions that led from the first counting arguments to the investigation of 196.

## The orbit of 196

Starting with 196, I reverse the decimal digits and add the result to the original number, then repeat the operation on each new sum. Whether a palindrome ever occurs remains open. The [proof map for 196](research/ghi/H.md) records which steps I have proved and which ones I would still need to settle the question.

Lean verifies the first 2,115 additions, so I can start the [closure argument](research/196_CLOSURE_REVIEW.md) from the exact row at that step. Every smaller positive seed reaches a palindrome within 24 additions. A proof that 196 never reaches one would therefore identify the least decimal Lychrel number.

Run `python -B -m research.closure_control_196` to reproduce the [numerical checks](research/closure_control_196.py). I discuss the limitations of finite tests in [the third paper](site/manuscripts/paper-03.pdf).

## Architecture

### Agent graph topology

The Research Manager selects dependency-ready work. A candidate then moves through the empirical, strategic, and formal gates in order before the Chronicler publishes the cycle record.

```mermaid
flowchart LR
    PM["Research Manager<br/>Select ready item"]
    EXP["Computationalist<br/>Counterexample gate"]
    STRAT["Proof Strategist<br/>Exact proof plan"]
    FORM["Formalizer<br/>Lean certificate"]
    CHRON["Chronicler<br/>Volume and telemetry"]

    PM -->|candidate| EXP
    EXP -->|survives| STRAT
    STRAT -->|module + declaration| FORM
    FORM -->|verified outcome| CHRON
    EXP -.->|counterexample or error| CHRON
```

Failures skip the remaining proof gates but still reach the Chronicler as recorded research outcomes. Lifecycle state is updated at each gate.

### Gated research loop

Each stage receives a typed record from the stage before it. Numerical evidence can stop a weak claim, while only Lean verification can certify one.

```mermaid
flowchart LR
    A[Validate curriculum] --> B[Select ready work]
    B --> C[Empirical search]
    C -->|survives| D[Proof plan]
    C -->|counterexample or error| X[Record stopped outcome]
    D --> E[Lean verification]
    D -->|invalid target| X
    E -->|certified| F[Update proven knowledge]
    E -->|verification fails| X
    F --> G[Publish volume and telemetry]
    X --> G
```

### Components

| Component | Responsibility | Primary output |
| --- | --- | --- |
| `main.py` | Orchestrates one research cycle and exposes the CLI | Cycle result and coordinated state changes |
| `agents/pm.py` | Validates the curriculum DAG, selects dependency-ready work, and enforces lifecycle transitions | `pm_state.json` |
| `agents/experimenter.py` | Constructs palindromes arithmetically in bases 2–16 and searches for counterexamples | Empirical result records |
| `agents/strategist.py` | Maps a candidate to a proof strategy and an exact Lean module/declaration target | Typed proof plan |
| `agents/formalizer.py` | Builds the Lean project, checks the named declaration, audits its axiom report, and emits a certificate | Verification certificate |
| `agents/chronicler.py` | Writes numbered volumes, Sunday outlooks, JSONL telemetry, and the static-blog indexes | `dispatches/`, `logs/`, and `site/` data |
| `formal/` | Contains the Lean definitions and theorems | Compiled Lean modules |
| `site/` | Serves the public blog, archives, About page, and architecture views | Static website |

## Curriculum and lifecycle

`pm_state.json` is the control plane. Each frontier item has a stable ID, tier, status, Lean target, dependency list, and optional empirical task. Before doing work, the Project Manager verifies that IDs are unique, dependencies exist, the dependency graph is acyclic, statuses are valid, and every proven ID points to an item in a proven state.

Only `QUEUED` items with proven dependencies are selected automatically. Deferred, blocked, or failed work requires an explicit activation or retry, preventing an unattended loop from repeatedly consuming the same bad task.

| Lifecycle group | Meaning |
| --- | --- |
| Queued | Ready when every dependency is proven |
| In progress | Passing through experiment, strategy, and verification gates |
| Proven | Exact Lean declaration and allowed axioms were verified |
| Stopped | Deferred, blocked, disproved, incomplete, or awaiting explicit retry |

State files and generated indexes are written atomically. Corrupt state is reported rather than silently replaced. Each cycle also receives a unique run ID so its events can be correlated in `logs/research_log.jsonl`.

## Verification and certificate model

The Formalizer checks the package and the specific theorem separately.

1. `lake build` establishes that the complete Lean package compiles.
2. A temporary probe imports the configured module, checks the exact qualified declaration, and prints its axiom dependencies.

A certificate is accepted only when both checks succeed, Lean reports no errors or proof holes, and every axiom belongs to the configured trust set (`propext`, `Quot.sound`, and `Classical.choice`).

I record the module, declaration and Lean toolchain together with the SHA-256 hash of the source file, so I can trace each result to the source I checked. The Formalizer combines these fields with the output of the Lean probe to compute the certificate ID.

## Publication data flow

```mermaid
flowchart LR
    A[State + Lean] --> B[Research pipeline]
    B --> C[Dispatches]
    B --> D[Telemetry]
    C --> E[Static blog]
```

The browser renders Markdown dispatches and mathematical notation, while the archives and research graph are driven by generated JSON. Article routes are allowlisted from `dispatches.json`, and rendered Markdown is sanitized before insertion into the page.

## Research roadmap

The [proof map](research/ghi/README.md) breaks the decimal investigation into individual results, missing lemmas and alternative proofs. Use the [searchable index](research/ghi/index.html) to trace a dependency in either direction.

The [research blocks](research/RESEARCH_BLOCKS.md) connect the work on digits, counting, arithmetic, sums and other bases to the three current questions in decimal reverse-and-add. The three branches seek a decimal Lychrel seed, a decision for 196 and a proof of universal termination.

[Settlement.lean](formal/Continuum/Settlement.lean) gives the common proof obligation for avoidance. Starting with a complete row of mirror sums, prove that each accepted row returns to the family after a positive number of additions, with at least one carry in every addition along the way. For [decimal existence](research/EXISTENCE_REVIEW.md) any realizable starting row suffices.

The [daily plan](research/LYCHREL_PLAN.md) records verification and publication order. Keep the existing gates and choose the next eligible LYC milestone. The [literature review](research/LYCHREL_LITERATURE.md) and [universal termination notes](research/UNIVERSAL_TERMINATION.md) give the background for testing new claims. Further fixed-width enumeration and energy renewal remain paused unless a proof needs them.

## Repository layout

```text
.
├── .github/workflows/ci.yml       # Python and Lean verification
├── agents/                        # Research roles
├── dispatches/                    # Canonical Markdown articles
├── formal/                        # Lean 4 Lake package
│   └── Continuum/                 # Definitions and certified theorems
├── logs/research_log.jsonl        # Append-only research telemetry
├── research/                      # Proof maps, investigations and numerical checks for 196
├── scripts/build_static_site.mjs  # Copies the publishable site into dist/
├── site/                          # Static blog source and generated indexes
├── tests/                         # Python unit and contract tests
├── main.py                        # Orchestrator and CLI
└── pm_state.json                  # Persistent curriculum state
```

## Running locally

### Prerequisites

- Python 3.10 or newer
- Lean 4 through `elan`, with the toolchain pinned in `formal/lean-toolchain`
- Node.js for the JavaScript checks in the test suite and the static site build

### Common commands

```bash
# Show the curriculum frontier and proven knowledge base
python -B main.py --status

# Execute one gated research cycle
python -B main.py --run-cycle

# Recheck every declaration in the proven knowledge base
python -B main.py --audit-certificates

# Publish the Research Manager's Weekly Research Outlook manually
python -B main.py --weekly-outlook

# Explicitly activate deferred/blocked work or retry a failed item
python -B main.py --activate CONJ-002
python -B main.py --retry CONJ-002

# Serve the blog locally
python -B main.py --serve --port 8765
```

In continuous mode the pipeline stops when no eligible work remains. Failed and deferred tasks require explicit reactivation.

```bash
python -B main.py --continuous --interval 30 --max-cycles 5
```

## Testing and continuous integration

I run the Python suite before building the Lean library and checking the recorded declarations.

```bash
python -B -m unittest discover -s tests -v
cd formal
lake build
cd ..
python -B main.py --audit-certificates
```

GitHub Actions repeats the Python tests, builds the pinned Lean package, and audits every recorded certificate on pushes and pull requests.

The tests use the small examples stored alongside the research code. Some larger searches also read locally generated binary tables or solver inputs. For the early prefix experiments, the [source manifest](research/agent_results/2026-12-14_2135_antigravity/evidence/external/manifest.json) records the URLs and checksums of the original data, and the [download script](research/agent_results/2026-12-14_2135_antigravity/experiments/fetch_sources.py) retrieves the current versions.

## Static deployment

The build script copies `site/` to `dist/`, preserving the relative paths of the articles and JSON files.

```bash
node scripts/build_static_site.mjs
```

The Sites manifest declares `dist/` as the public directory. Research source, tests, and Lean files remain in the repository but are excluded from the deployed web artifact.

## Scope and trust boundaries

- When a numerical search finds no counterexample, the candidate advances to the formal checks.
- The strategist uses deterministic proof templates for the supported curriculum.
- A certificate verifies the named declaration and its reported axiom dependencies. I still have to check that the prose states the same result as the declaration.
- The frontend is static. KaTeX and Marked are loaded from pinned CDN versions, so rich article rendering requires network access in the reader's browser.
- The curriculum and trust policy are repository configuration. Changes to either should be reviewed like source code.
