# Independent mixed-seam prefix pilot

Read PROGRESS.md for the final bounds. The exact target is the phase-zero prefix in sections 4–6 of [Exceptional dynamics](../../../EXCEPTIONAL_DYNAMICS.md). A positive certificate would also need independent confirmation with renewal, full integer replay and the insertion argument.

## Coverage

The alphabet is the 19 raw mirror sums. Index 0 is forced to 17. For lengths at least three use all four possible growth triples from [Three boundary](../../../THREE_BOUNDARY.md) section 2. The theorem is eventual, which suffices here. If the prefix returned after 24b frames with inserted blocks, the insertion identity would put that same initial triple at arbitrarily late returns. For lengths at least five also apply section 5 of Exceptional dynamics. At phase zero the last sum must be 3 or 7. With 3 the preceding u-code is 3, forcing raw 3 or 12. With 7 the code is 4 or 9, allowing raw 4, 13, 9 or 18. Allow all six tails even when incompatible with the earlier bits. Thus for n at least five the complete necessary list has 24 times 19^(n−5) entries. Widths below five are handled separately. These are theorem-dependent bounds for this certificate only.

The independent Node program explicitly folds the symmetric word after ordinary digit emission. Each frame requires the mixed seam polarity and 17 at the start, the second growth edge 17, the new 9 with opposite flanking carries, the closing edge 17 and the prescribed center. Counts in survived[t] are entrants to frame t with initial polarity accepted, with survived[24] reserved for complete passes. Each best[t] is the first such entrant. No reference routine is used by the Node search. Python compares all counts through n=7 against cap and replays the stored representatives thereafter.

## Rerun from the repository root

~~~powershell
$folder = 'research/agent_results/mixed-seam-prefix/pilot'
node "$folder/pilot.cjs" 10
python -B "$folder/check.py"
~~~

For future work use node pilot.cjs MAX_WIDTH MIN_WIDTH FRAMES PART PARTS with integer arguments, FRAMES a positive multiple of 24, zero-based PART. At n ≥ 6 this partitions the fourth raw letter by residue modulo PARTS. For example use 11 11 24 0 19 then the remaining 18 parts. One JSON file per completed width and part. Skip completed files when resuming. A partial shard is inconclusive. Costs grow by a factor of 19 per width, so derive tighter safe constraints before advancing far.
