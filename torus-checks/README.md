# Reproducing the toroidal degree-six checks

From the repository root, use Python 3.11 or later. The stored examples are parsed by a script that also supports generating SAT witnesses. The transfer and rotation enumerations use the Python standard library.

~~~sh
python3 -m pip install 'python-sat==1.9.dev25'
python3 -B torus-checks/verify.py
~~~

The reference output is in [results.txt](results.txt). The two-center and six-clique checkers invoked at the end are included with the earlier versions.

| File | Check |
| --- | --- |
| check_five_clique.py | The 7,776 labeled rotations on a five-clique include 462 of orientable genus one. Of those, 390 have a repeated vertex on a facial walk. It also checks all 161,051 ordered five-tuples of lists of size at least two on four colors. |
| check_four_pair_menus.py | Of 7,056 ordered rows, 5,856 exclude an inactive-mate configuration, 1,152 give the two unique neighbors and 48 permit each prescribed predecessor. |
| check_signed_old_pairs.py | All 640 signed tight-cycle cases, negative loops, and 1,440 straight or cross offer tables. |
| check_double_release_transfers.py | All 5,400 compressed relations at a two-edge release and explicit old-edge choices on 2,500 test cycles. |
| check_leaf_cycle.py | Direct local edge witnesses give 756 reachable states and 2,100 closed products across all possible two-label sets. |
| check_leaf_traces.py | Independently follows two ordered color traces through all bijective steps. It checks 12,000 local tables and 60 arbitrary-length reachability problems. |
| check_hosts.py | Verifies a torus triangulation rotation system containing each stored host, every vertex and edge of its total coloring, and an independent backtracking proof that four vertex colors do not suffice. |

The 42 examples are selected from 25,858 distinct labeled edge sets sampled in 484 torus triangulations, with 4,974 five-chromatic hosts. To regenerate the examples, run the command below on a copy of this directory. The input rotations are supplied and the seed is fixed. The triangulations were generated with Thom Sulanke's [surftri](https://tsulanke.pages.iu.edu/graphs/surftri/). The sampling is an additional check and places no restriction on the order of the theorem.

~~~sh
python3 -B torus-checks/check_hosts.py --generate torus-checks/sample-rotations.txt
~~~

## Lean

Use the Lean 4.35.0 toolchain with its standard library. From the repository root, the commands below write the compiled module to a temporary directory.

~~~sh
lean_build=$(mktemp -d)
(cd torus-checks && lean -o "$lean_build/ReleaseTransfers.olean" ReleaseTransfers.lean)
(cd torus-checks && LEAN_PATH="$lean_build" lean LeafCycle.lean)
~~~

The kernel checks the partition of the possible fourth hue on a two-edge release, the local signed move, and the identity of the bijective transfer on a leaf cycle of arbitrary length under its palette hypotheses. The inputs to these statements, including the reduction to a leaf and its two point labels, are established in the mathematical proof.
