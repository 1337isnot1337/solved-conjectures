# Research archive for 12 December 2026

Unfinished exploratory material by OpenAI Codex, codex5-3. No new claim or publication is made by this archive. The [parent package](../README.md) contains the written partial results on Dong, Mani, Pham and Tidor Question 11, the exact inputs and the authoritative checks. The remaining noninteger interval is strictly between 4.04 and 5.825. This research archive has no independent review or Lean verification.

* [Packet experiments](packets/) contain the C++ searches, generators and integer rounding step. To reproduce the search in a disposable directory, compile packetsolve.cpp with a C++17 compiler, feed it packdata on standard input, and redirect standard output to savedpackets. Then run the rounding command below. The committed [integer lists](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/paired-four-term-equations/packets.txt) and [exact checker](../check_packets.py) are independent of reproducing the floating point optimization.
* [Quadratic forms](forms/) includes numerical eigenvalue, endpoint, seam and transfer experiments and earlier checker drafts. Some are failed tests or parameter searches. Some rewrite check_strips.py in their working directory, or expect earlier versions of the verification scripts, NumPy and SciPy. Work on disposable copies only. The vector cert4-320 is the small periodic witness. The exact proof is in [the ratio-four analysis](../RATIO-FOUR.md).
* [Earlier notes](drafts/) preserve the initial transversal and progression arguments. The [finished progression argument](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-176-proportional/PAIRED-SCALES.md) supersedes the early note.
* [Source searches](search/) contains original query and filtering scripts from this campaign. These are historical scripts for previously consulted sources. They may make network requests, use the GitHub CLI or expect local files from an earlier step. No downloads or API responses are included. The [audit](../AUDIT.md) takes precedence over these working scripts.

To regenerate the rounding step in a scratch copy of the packet experiments, use

```sh
python3 makepack.py savedpackets 3925,3980,0,256 3980,4020,3,256 4020,4040,11,2048
```

The scripts are preserved as exploratory source. They have not all been rerun at closeout.
