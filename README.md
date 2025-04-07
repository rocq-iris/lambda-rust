# RustHornBelt Rocq Development

This is the updated version of RustHornBelt.


## Prerequisites

This version is known to compile with Rocq 9.0.1.

## Building from source

When building from source, we recommend to use opam (2.0.0 or newer) for
installing the dependencies. This requires the following two repositories:

    opam repo add coq-released https://coq.inria.fr/opam/released
    opam repo add iris-dev https://gitlab.mpi-sws.org/iris/opam.git

Once you got opam set up, run `make build-dep` to install the right versions
of the dependencies.

Run `make -jN` to build the full development, where `N` is the number of your
CPU cores.

To update, do `git pull`. After an update, the development may fail to compile
because of outdated dependencies. To fix that, please run `opam update`
followed by `make build-dep`.

## For Developers: How to update the Iris dependency

- Do the change in Iris, push it.
- Wait for CI to publish a new Iris version on the opam archive, then run
  `opam update iris-dev`.
- In lambdaRust, change the `opam` file to depend on the new version.
- Run `make build-dep` (in lambdaRust) to install the new version of Iris.
  You may have to do `make clean` as Coq will likely complain about `.vo` file
  mismatches.
