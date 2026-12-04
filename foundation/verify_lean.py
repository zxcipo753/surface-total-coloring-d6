"""Build the local theorems, check their axiom reports, and replay the modules.

Usage: python3 verify_lean.py /path/to/mathlib4
The checkout must be built at the revision below. Put its Lean toolchain on PATH.
"""
import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(sorry|sorryAx|admit|native_decide|axiom|unsafe|ofReduceBool|ofReduceNat|implemented_by)\b"
                       r"|debug\.skipKernelTC|@\[\s*extern\b")
SOURCE = Path(__file__).resolve().parent / "lean"
REPORT = re.compile(r"^'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)$", re.MULTILINE)
EXPORTS = {
    "DenseWindow": ["oneOfFour", "hitsEveryCover", "uncoveredRimEdge",
                    "windowAlongWord", "circularSlotsInjective"],
    "MaximalKempe": ["noCommonMissing", "blankConnected", "twoBlankTargets"],
    "TriangleRefill": ["triangleTest", "survivorTriangle", "refillTriangle"],
    "RimRotation": ["realizeRotation"],
    "SelectedRim": ["selectedRim"],
    "RotateBlank": ["rotateFrame", "rotateBlank", "rotateFamily"],
    "DisjointRims": ["missingEndOnRim", "uniqueMissing", "equalPairBlank", "constructFamily"],
    "BlankAssignments": ["localAssignment", "specifiedFrames", "allBlankFrames"],
    "RankedFrames": ["extremum", "exactFrames"],
    "RetagRotation": ["completeRotation"],
    "TrianglePivot": ["pivotEdge", "pivotDecreases", "pivotObstruction", "swapDecreases",
                      "swapObstruction", "sharedSiteSwap", "dropAtBlank"],
    "TriangleIsolation": ["isolated", "exteriorAtEverySite", "isolatedExtremum"],
    "ContactSpacing": ["neighbours", "distanceTwo", "separatedContacts"],
    "ExteriorKempe": ["oddEscape", "firstHit", "classMass_eq_weight", "switchCounts"],
    "GenuineLinks": ["exposeEnds", "exposeSites", "offEveryRim", "gainsEarlier", "rankedLink", "contactBlocksLink"],
    "RimEscape": ["escapeSite", "release", "singletonGap"],
    "LinkConcentration": ["adjacentTargets", "concentrated", "noAligned"],
    "OddRimGap": ["subdivision", "safeSite"],
    "KempeTransport": ["strictDescent", "validTransport", "cutTest", "preparedGap", "sourceVanishes"],
    "BalancedEscape": ["balance", "atMissingEnd"],
    "PreparedRims": ["prepare"],
    "ProtectedTriangles": ["noEarlier", "rankedFamily"],
    "SubfamilyMarks": ["allCompatible", "setPair", "extendDouble"],
    "DoubleReinsertion": ["positions"],
    "MinimalFamily": ["chooseMinimal", "reinsert", "twoFreeSites"],
    "DoubleContacts": ["dichotomy"],
    "DoubleContactReduction": ["insertFirst", "disjointDoubles"],
    "CriticalFamily": ["ofNoEight", "firstTargetOfExclusion"],
    "CriticalPrograms": ["disjointPlan", "plans"],
    "PhysicalReadout": ["realize", "compatible"],
    "CriticalSelection": ["plan", "select", "one", "sameEnd"],
    "UtilityMinor": ["branchSets"],
    "EightTotal": ["exclude", "firstTarget", "eightTotalOfFourColourable"],
    "TriangleInsertion": ["oneBanPerHue", "twoDoublePlacements", "blockedSingle"],
    "PortSelection": ["reverseTrace", "traceIrreflexive", "terminalPartnerUnique", "normalize", "noSelf", "solveNetwork"],
    "CirclePorts": ["tagRules", "uniqueDouble", "genuineMatching", "selectedOneWire", "addFreeWires"],
    "Pentagon": ["markPentagon"],
    "Propagation": ["colourPath", "noColouring_iff_trace"],
    "SaturatedRing": ["saturatedRing"],
    "Simultaneous": ["extend_iff"],
    "SubcubicDensity": ["minimumExplosion", "potentialAfterExplosion"],
}


# The shared closure modules have several namespaces, some spanning multiple files.
CLOSURE_EXPORTS = {
    "FirstTarget": ["firstTarget_iff"],
    "FiveLinks": ["FiveLinks.subdivisionOfChecked", "FiveLinks.fiveSpokes_forceGap"],
    "PentagonContacts": ["PentagonContacts.privateSite"],
    "Chains": ["Chains.boundary_twice", "Chains.boundary_doubleCone"],
    "Explosion": ["Chains.fillsOfDeleteExplode"],
    "GraphFilling": ["GraphFilling.subcubicFills"],
    "Carriers": ["Chains.existsCarrier"],
    "Colourful": ["Chains.colourfulFace"],
    "Transversal": ["Transversal.densityTransversal"],
    "PartDensity": ["PartDensity.everyUnion", "PartDensity.controlsTransversal"],
    "ListPeeling": ["Lists.surplusOn", "Lists.fromCore"],
    "ListCore": ["Lists.fromUniform"],
    "CycleCore": ["Lists.Rim.linkedCore"],
    "RimLists": ["Lists.Rim.listCore"],
    "ResidualPalette": ["Residual.listDegrees", "Residual.eightFromListed"],
    "LineRim": ["Residual.extraEdgeCore"],
    "PureRim": ["Residual.pureRimLists"],
    "ConnectedResidual": ["Residual.connectedListed"],
    "Residual": ["Residual.residualListed", "Residual.eightFromMarks"],
    "MarkedPartial": ["Residual.eightFromRotated"],
    "Assembly": ["totalOfAssignments", "firstTargetOfAssignments"],
    "OptionDirections": ["OptionDirections.controlsExist", "OptionDirections.optionTransversal"],
    "SelectionNetwork": ["SelectionNetwork.traceOptionUnique", "SelectionNetwork.selectAndSolve"],
    "SpokeGeometry": ["FiveLinks.actualFiveSpokes", "FiveLinks.fullLinkTargetLength"],
    "FullDirections": ["fullContactTargetLength", "fullDirectionTarget"],
    "DoubleExclusions": ["OptionDirections.Exclusions.twoInPart"],
    "PhysicalOptions": ["OptionDirections.physicalGeometry", "OptionDirections.physicalTransversal"],
    "FullPentagon": ["OptionDirections.classifyFullPentagon"],
    "TerminalRoutes": ["SelectionNetwork.Ports.partnerUnique", "SelectionNetwork.Ports.covers"],
    "PhysicalNetwork": ["SelectionNetwork.Ports.localRoutes", "SelectionNetwork.Ports.selectPhysical"],
    "RimContacts": ["RimContacts.sameCircle", "RimContacts.nearbyCircle", "RimContacts.doubleAtSite",
                    "RimContacts.oneDouble", "RimContacts.windowNoLink"],
    "SingleFamily": ["SingleFamily.rims"],
    "FamilyWindows": ["SingleFamily.touchUnique", "SingleFamily.exclusions", "SingleFamily.toDoubleWindows"],
    "FamilyPentagon": ["SingleFamily.fullAt", "SingleFamily.densityAndTransversal"],
    "IncidenceTable": ["SingleFamily.combinedMatching", "SingleFamily.Table.ports",
                       "SingleFamily.Table.hasSingleWires", "SingleFamily.Table.selectAndActivate"],
    "WindowSelection": ["WindowSelection.groupOwner", "WindowSelection.exclusions", "WindowSelection.avoidsIssued"],
    "WindowOccupancy": ["WindowSelection.uniqueOccupation", "WindowSelection.unoccupiedEdge"],
    "ActualIncidence": ["SingleFamily.incidence", "SingleFamily.actualTable"],
    "CanonicalSelection": ["SingleFamily.compatibleTags", "SingleFamily.selectActual"],
    "PentagonSelection": ["PentagonSelection.oneInHue", "PentagonSelection.unlikeUnoccupied"],
    "AuxiliaryPrograms": ["AuxiliaryPrograms.matching", "AuxiliaryPrograms.oneWire", "AuxiliaryPrograms.preserve",
                          "AuxiliaryPrograms.freePosition", "AuxiliaryPrograms.selectPrograms"],
    "DoublePlan": ["DoublePlan.freeNear", "DoublePlan.disjoint"],
    "PentagonPlan": ["PentagonPlan.plan"],
    "DensePlan": ["DensePlan.certifiedWindow", "DensePlan.plan"],
    "SparseGap": ["SparseGap.ofSparse"],
    "SparsePlan": ["SparsePlan.plan", "SparsePlan.touching"],
    "PhysicalPins": ["PhysicalPins.independent"],
    "Audit.TargetScope": ["Audit.totalIff", "Audit.totalChromaticBound", "Audit.subdivisionIff",
                          "Audit.maxDegreeIff", "Audit.targetIffTextbook"],
    "Audit.ScopeExamples": ["Audit.Examples.branchDegree", "Audit.Examples.allPairs",
                            "Audit.Examples.subdividedFiveScope", "Audit.Examples.completeSixContains",
                            "Audit.Examples.oneEdgeNeedsThree"],
    "Audit.VerifiedConclusion": ["Audit.eightOnTotalGraph", "Audit.subdividedFiveTotal"],
}

BRIDGE_EXPORTS = {"MarkedRotations": ["realizeChoices", "eightFromRimChoices"]}


def run(argv, cwd, env):
    result = subprocess.run(argv, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError("{} exited {}\n{}".format(argv[0], result.returncode, result.stdout))
    return result.stdout.strip()


def dependency_order(modules, sources):
    dependencies = {}
    for name in modules:
        path = Path(*name.split(".")).with_suffix(".lean")
        imports = re.findall(r"^(?:public\s+)?import\s+([\w.]+)", sources[path].decode("utf8"), re.MULTILINE)
        local = {dep for dep in imports if (SOURCE / Path(*dep.split(".")).with_suffix(".lean")).is_file()}
        if not local <= modules.keys():
            raise RuntimeError("Local imports missing from inventory: " + str(local - modules.keys()))
        dependencies[name] = local
    ordered = []
    while dependencies:
        ready = [name for name, deps in dependencies.items() if deps.issubset(ordered)]
        if not ready:
            raise RuntimeError("Cycle in local Lean module dependencies")
        for name in ready:
            ordered.append(name)
            del dependencies[name]
    return ordered


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib", type=Path)
    parser.add_argument("--export-oleans", type=Path, metavar="DIRECTORY",
                        help="copy the replayed local objects to an empty directory for the plane-map check")
    args = parser.parse_args()
    lib = args.mathlib.resolve()
    env = os.environ.copy()
    revision = run(["git", "rev-parse", "HEAD"], lib, env)
    if revision != MATHLIB:
        raise RuntimeError("Expected mathlib {}, got {}".format(MATHLIB, revision))
    lake = shutil.which("lake")
    if not lake:
        raise RuntimeError("lake must be on PATH")
    prefix = [lake, "-d", str(lib), "env"]
    sysroot = Path(run(prefix + ["lean", "--print-prefix"], lib, env))
    version = run([str(sysroot / "bin" / "lean"), "--version"], lib, env)
    if "version 4.35.0," not in version:
        raise RuntimeError("Expected Lean 4.35.0, got " + version)
    print(version, flush=True)
    print("mathlib " + revision, flush=True)
    env["PATH"] = os.pathsep.join((str(sysroot / "bin"), env.get("PATH", "")))
    search = run(prefix + ["printenv", "LEAN_PATH"], lib, env)
    if {file.stem for file in SOURCE.glob("*.lean")} != set(EXPORTS) | set(BRIDGE_EXPORTS):
        raise RuntimeError("Lean sources differ from the expected module list")
    modules = {name: ["PlanarTotal.{}.{}".format(name, theorem) for theorem in theorems]
               for name, theorems in EXPORTS.items()}
    modules.update({"Closure." + name: ["PlanarTotal.Closure." + theorem for theorem in theorems]
                    for name, theorems in CLOSURE_EXPORTS.items()})
    modules.update({name: ["PlanarTotal.{}.{}".format(name, theorem) for theorem in theorems]
                    for name, theorems in BRIDGE_EXPORTS.items()})
    with tempfile.TemporaryDirectory(prefix="planar-total-check-") as build:
        env["LEAN_PATH"] = build + os.pathsep + search
        snapshot = Path(build) / "source"
        sources = {}
        digest = hashlib.sha256()
        for name in sorted(modules):
            path = Path(*name.split(".")).with_suffix(".lean")
            data = (SOURCE / path).read_bytes()
            (snapshot / path).parent.mkdir(parents=True, exist_ok=True)
            (snapshot / path).write_bytes(data)
            sources[path] = data
            digest.update(str(path).encode("utf8") + b"\0" + data + b"\0")
        print("Source set SHA-256 " + digest.hexdigest(), flush=True)
        order = dependency_order(modules, sources)
        for module in order:
            expected = modules[module]
            relative = Path(*module.split("."))
            file = snapshot / relative.with_suffix(".lean")
            compiled = Path(build) / relative.with_suffix(".olean")
            compiled.parent.mkdir(parents=True, exist_ok=True)
            source = file.read_text(encoding="utf8")
            if FORBIDDEN.search(source):
                raise RuntimeError("Forbidden declaration or tactic in " + file.name)
            statements = re.findall(r"^#print axioms ([\w.]+)\s*$", source, re.MULTILINE)
            if statements != expected:
                raise RuntimeError("Export list differs in " + file.name)
            output = run([str(sysroot / "bin" / "lean"), "-o", str(compiled),
                          str(relative.with_suffix(".lean"))], snapshot, env)
            audited = []
            diagnostic = REPORT.sub("", output).strip()
            if diagnostic:
                raise RuntimeError("Unexpected diagnostic in {}\n{}".format(file.name, diagnostic))
            for match in REPORT.finditer(output):
                name, names = match.groups()
                used = {s.strip() for s in (names or "").split(",") if s.strip()}
                if not used <= AXIOMS:
                    raise RuntimeError("Unexpected axiom for {}: {}".format(name, used - AXIOMS))
                audited.append(name)
            if statements != audited:
                raise RuntimeError("Missing axiom report in " + file.name)
            print(output, flush=True)
        checked = []
        for start in range(0, len(order), 4):
            targets = order[start:start + 4]
            replay = run([str(sysroot / "bin" / "leanchecker"), "--verbose"] + targets, snapshot, env)
            print(replay, flush=True)
            checked.extend(re.findall(r"^replaying ([\w.]+)$", replay, re.MULTILINE))
        if set(checked) != set(modules) or len(checked) != len(modules):
            raise RuntimeError("Kernel replay module list differs from the source set")
        if any(data != (SOURCE / path).read_bytes() for path, data in sources.items()):
            raise RuntimeError("A checked source changed during verification")
        if args.export_oleans is not None:
            destination = args.export_oleans.resolve()
            destination.mkdir(parents=True, exist_ok=True)
            if any(destination.iterdir()):
                raise RuntimeError("The export directory must be empty: " + str(destination))
            for name in order:
                relative = Path(*name.split("."))
                parent = destination / relative.parent
                parent.mkdir(parents=True, exist_ok=True)
                for obj in (Path(build) / relative.parent).glob(relative.name + ".*"):
                    if obj.is_file():
                        shutil.copyfile(obj, parent / obj.name)
            (destination / "source-sha256.txt").write_text(digest.hexdigest() + "\n")
    print("Kernel replay passed for {} local modules and {} audited declarations.".format(
        len(modules), sum(map(len, modules.values()))))


if __name__ == "__main__":
    try:
        main()
    except (OSError, RuntimeError) as error:
        sys.exit(str(error))
