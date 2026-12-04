module

public import Mathlib.Tactic

@[expose] public section

/- Each of the five sites may meet a single of either complementary hue.
   A mask x or y records its contacts. An occupant is encoded by one plus its
   site, with zero meaning absent. A rule stores two matching edges per hue
   and two pairs of exclusions. Zero in any field means the field is unused. -/
namespace PlanarTotal.Pentagon

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def left (e : Nat) := (e-1) % 5
def right (e : Nat) := ((e-1) / 5) % 5
def digit (c i : Nat) := (c >>> (5*i)) % 32

def near (x i : Nat) : Bool := x.testBit i || x.testBit ((i+1)%5) || x.testBit ((i+4)%5)

def matching (x e f : Nat) : Bool :=
  let legal (j : Nat) := j == 0 || (j ≤ 25 && left j != right j && near x (left j) && near x (right j))
  legal e && legal f && (e == 0 || f == 0 ||
    (left e != left f && left e != right f && right e != left f && right e != right f))

def legal (x y c : Nat) : Bool :=
  let pair (j : Nat) := j == 0 || (j ≤ 25 && left j != right j && x.testBit (left j) && y.testBit (right j))
  matching x (digit c 0) (digit c 1) && matching y (digit c 2) (digit c 3) &&
    pair (digit c 4) && pair (digit c 5)

def forbidden (j a b : Nat) : Bool := j != 0 && a == left j + 1 && b == right j + 1

def admissible (x y c a b : Nat) : Bool :=
  (a == 0 || x.testBit (a-1)) && (b == 0 || y.testBit (b-1)) && (a == 0 || a != b) &&
  !forbidden (digit c 4) a b && !forbidden (digit c 5) a b

/-- Bit j of lane i equals the colour at site i in the j-th binary labelling. -/
private def lane (i : Nat) : Nat := #[2863311530,3435973836,4042322160,4278255360,4294901760][i]?.getD 0
private theorem allLanes : ∀ (s : Fin 5) (j : Fin 32),
    (lane s.val).testBit j.val = j.val.testBit s.val := by decide +kernel

private def diff (i j : Nat) := lane i ^^^ lane j
private theorem diffSpec {s t : Nat} (hs : s<5) (ht : t<5) (j : Fin 32) :
    (diff s t).testBit j.val = true ↔ j.val.testBit s ≠ j.val.testBit t := by
  rw [diff, Nat.testBit_xor, allLanes ⟨s,hs⟩ j, allLanes ⟨t,ht⟩ j]
  simp

private def edgeMask (e : Nat) := if e=0 then 4294967295 else diff (left e) (right e)
private def allowed (c : Nat) := edgeMask (digit c 0) &&& edgeMask (digit c 1) &&&
  edgeMask (digit c 2) &&& edgeMask (digit c 3)

def respects (j : Fin 32) (e : Nat) : Prop := e=0 ∨ j.val.testBit (left e) ≠ j.val.testBit (right e)

private theorem respectsSpec (j : Fin 32) (e : Nat) : (edgeMask e).testBit j.val = true ↔ respects j e := by
  by_cases he : e=0
  · subst e
    have h : ∀ k : Fin 32, (4294967295 : Nat).testBit k.val = true := by decide +kernel
    simp [edgeMask, respects, h]
  · simpa [edgeMask, respects, he] using diffSpec (s:=left e) (t:=right e)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) j

def freeEdge (a b i : Nat) : Bool :=
  a != i+1 && b != i+1 && a != (i+1)%5+1 && b != (i+1)%5+1

private def rimMask (a b : Nat) (ts : List Nat) : Nat := match ts with
  | [] => 0
  | i :: is => (if freeEdge a b i then diff i ((i+1)%5) else 0) ||| rimMask a b is

private theorem rimSpec (a b : Nat) (j : Fin 32) (ts : List Nat) (small : ∀ i ∈ ts, i < 5) :
    (rimMask a b ts).testBit j.val = true ↔ ∃ i ∈ ts, freeEdge a b i = true ∧
      j.val.testBit i ≠ j.val.testBit ((i+1)%5) := by
  induction ts with
  | nil => simp [rimMask]
  | cons i is ih =>
    have lt := small i (by simp)
    have rest := ih (fun t h => small t (by simp [h]))
    simp only [rimMask, Nat.testBit_or, Bool.or_eq_true, List.exists_mem_cons_iff]
    rw [rest]
    cases h : freeEdge a b i <;> simp [diffSpec lt (Nat.mod_lt _ (by decide)) j]

private def certifies (x y c : Nat) : Bool :=
  legal x y c && (List.range 6).all fun a => (List.range 6).all fun b =>
    !admissible x y c a b || (allowed c &&& rimMask a b (List.range 5)) == allowed c

def entries : Array (Array Nat) := #[
  #[0, 22, 11, 23, 17, 24, 582, 24, 23, 23, 23, 23, 780, 780, 780, 780, 16, 17, 18, 18, 780, 780, 780, 780, 11, 12, 780, 780, 780, 780, 780, 780],
  #[22528, 22528, 2118668, 23, 3168256, 24, 3168274, 24, 4216832, 12, 780, 780, 780, 780, 780, 780, 5249048, 17, 18, 18, 780, 780, 780, 780, 4216850, 12, 780, 780, 780, 780, 780, 780],
  #[11264, 6302742, 11264, 23, 8394770, 24, 12870, 24, 9448448, 13030, 13030, 13030, 9449496, 13030, 13030, 13030, 10497024, 10498072, 18, 18, 12886, 12886, 12886, 12886, 597, 597, 597, 597, 597, 597, 597, 597],
  #[23552, 23552, 23552, 23552, 3560448, 24, 3167250, 24, 414720, 414744, 414744, 414744, 414744, 414744, 414744, 414744, 10900480, 10498072, 18, 18, 23308, 23308, 23308, 23308, 414738, 414738, 414738, 414738, 732940, 732940, 732940, 732940],
  #[17408, 11551744, 12601350, 11547366, 17408, 24, 12870, 24, 14692376, 19212, 19212, 19212, 19212, 19212, 19212, 19212, 15746048, 774, 774, 774, 6, 774, 774, 774, 15747851, 774, 774, 774, 6, 774, 774, 774],
  #[24576, 24576, 24576, 24576, 24576, 24576, 24576, 24576, 414720, 612376, 612376, 612376, 612376, 612376, 612376, 612376, 595968, 595992, 595992, 595992, 595992, 595992, 595992, 595992, 409618, 792588, 409618, 792588, 792588, 792588, 792588, 792588],
  #[595968, 12130304, 16384, 11550743, 16384, 24, 16384, 24, 10033152, 18182, 18182, 18182, 9443352, 18182, 18182, 18182, 595968, 595992, 595992, 595992, 595992, 595992, 595992, 595992, 596747, 569094, 569094, 569094, 569094, 569094, 569094, 569094],
  #[24576, 24576, 24576, 24576, 24576, 24576, 24576, 24576, 414720, 414744, 414744, 414744, 414744, 414744, 414744, 414744, 595968, 595992, 595992, 595992, 595992, 595992, 595992, 595992, 596720, 10033932, 770630, 10033932, 10033932, 10033932, 10033932, 10033932],
  #[23552, 16800768, 17849344, 405, 18898956, 19212, 17850374, 405, 23552, 12, 19211, 405, 19212, 19212, 19211, 405, 20995088, 16801798, 19211, 405, 19212, 19212, 19211, 405, 11, 12, 19211, 405, 19212, 19212, 19211, 405],
  #[23552, 12288, 611328, 414743, 792576, 612376, 797714, 414744, 12288, 12288, 414744, 414744, 612376, 612376, 414744, 414744, 12288, 12288, 611352, 414744, 612376, 612376, 611352, 414744, 12288, 12288, 414744, 414744, 612376, 612376, 414744, 414744],
  #[23552, 798720, 21504, 414743, 792576, 612376, 21504, 414744, 21504, 414744, 21504, 414744, 21504, 414744, 21504, 414744, 595968, 612376, 611352, 414738, 612376, 612376, 611352, 414738, 611352, 414738, 611352, 414738, 611352, 414738, 611352, 414738],
  #[23552, 798720, 611328, 414743, 792576, 612376, 797714, 414744, 414720, 414744, 414744, 414744, 414744, 414744, 414744, 414744, 595968, 612376, 611352, 414738, 612376, 612376, 611352, 732940, 414738, 414738, 414738, 414738, 732940, 732940, 732940, 732940],
  #[798720, 798720, 18624512, 799462, 22528, 612376, 18624530, 771846, 22528, 612376, 18182, 771846, 22528, 612376, 18182, 771846, 16527360, 798726, 18182, 771846, 6, 798726, 18182, 771846, 16341016, 798726, 18182, 771846, 6, 798726, 18182, 771846],
  #[798720, 798720, 611328, 799462, 792576, 612376, 797714, 414744, 414720, 612376, 414744, 414744, 612376, 612376, 414744, 414744, 595968, 798726, 578584, 760588, 595992, 792588, 578584, 760588, 409618, 792588, 414743, 760588, 792588, 792588, 760588, 760588],
  #[798720, 798720, 21504, 799462, 792576, 612376, 21504, 414744, 21504, 414744, 21504, 414744, 21504, 414744, 21504, 414744, 595968, 613126, 611334, 18422540, 595992, 596748, 611334, 18422540, 596747, 10033932, 611334, 11246348, 611334, 10033932, 611334, 11246348],
  #[798720, 798720, 611328, 799462, 792576, 612376, 797714, 414744, 414720, 414744, 414744, 414744, 414744, 414744, 414744, 414744, 595968, 613126, 611334, 18422540, 595992, 596748, 569094, 18422540, 596720, 10033932, 770630, 11246348, 10033932, 10033932, 11246348, 11246348],
  #[16384, 22036502, 23085056, 23093260, 24133632, 22278, 582, 582, 25187346, 12, 25174, 25174, 24141836, 22278, 582, 582, 16384, 17, 18, 18, 6, 22278, 582, 582, 11, 12, 25174, 25174, 6, 22278, 582, 582],
  #[17408, 17408, 23861248, 23086103, 792576, 578584, 792594, 792594, 4986880, 12, 23308, 23308, 792588, 792588, 738060, 738060, 17408, 17408, 18, 18, 578584, 578584, 792594, 792594, 4772888, 12, 23308, 23308, 792588, 792588, 738060, 738060],
  #[18432, 18432, 18432, 18432, 792576, 595992, 792594, 595992, 414720, 611352, 611352, 611352, 578584, 578584, 611334, 611334, 18432, 18432, 18432, 18432, 595992, 595992, 595992, 595992, 611352, 611352, 611352, 611352, 611334, 611334, 611334, 611334],
  #[18432, 18432, 18432, 18432, 792576, 595992, 792594, 595992, 414720, 414744, 414738, 414738, 760588, 760588, 10033932, 10033932, 18432, 18432, 18432, 18432, 595992, 595992, 595992, 595992, 414738, 414738, 414738, 414738, 10033932, 10033932, 10033932, 10033932],
  #[798720, 798720, 611328, 612364, 6144, 595992, 792594, 595992, 6144, 612376, 612376, 612376, 6144, 595992, 595992, 595992, 6144, 595992, 595992, 595992, 6144, 595992, 595992, 595992, 6144, 595992, 595992, 595992, 6144, 595992, 595992, 595992],
  #[798720, 798720, 611328, 612364, 792576, 595992, 792594, 595992, 414720, 612376, 612376, 612376, 792588, 792588, 596748, 596748, 595968, 595992, 595992, 595992, 595992, 595992, 595992, 595992, 409618, 792588, 409618, 596748, 792588, 792588, 596748, 596748],
  #[798720, 798720, 611328, 612364, 792576, 595992, 792594, 595992, 414720, 611352, 611352, 611352, 578584, 578584, 611334, 569094, 595968, 595992, 595992, 595992, 595992, 595992, 595992, 595992, 596747, 569094, 611334, 569094, 611334, 569094, 611334, 569094],
  #[798720, 798720, 611328, 612364, 792576, 595992, 792594, 595992, 414720, 414744, 414738, 732940, 760588, 760588, 10033932, 10033932, 595968, 595992, 595992, 595992, 595992, 595992, 595992, 595992, 596720, 10033932, 770630, 10033932, 10033932, 10033932, 10033932, 10033932],
  #[11264, 17388544, 611328, 611340, 24728576, 16966, 611334, 770630, 11264, 12, 611352, 611340, 24728600, 16966, 611334, 770630, 11264, 17388568, 611352, 611340, 6, 16966, 611334, 770630, 11264, 12, 611352, 611340, 6, 16966, 611334, 770630],
  #[12288, 12288, 611328, 611340, 792576, 792588, 798278, 18422540, 12288, 12288, 414738, 414738, 792588, 792588, 18422540, 18422540, 12288, 12288, 611352, 414738, 595992, 792588, 569094, 18422540, 12288, 12288, 414738, 414738, 792588, 792588, 18422540, 18422540],
  #[798720, 798720, 611328, 611340, 792576, 409618, 611334, 770630, 414720, 414744, 611352, 414738, 578584, 414743, 611334, 770630, 595968, 612376, 611352, 414738, 595992, 409618, 611334, 770630, 611352, 414738, 611352, 414738, 611334, 770630, 611334, 770630],
  #[798720, 798720, 611328, 611340, 792576, 792588, 798278, 18422540, 414720, 414744, 414738, 414738, 760588, 760588, 23829260, 23829260, 595968, 612376, 611352, 414738, 595992, 596748, 569094, 18422540, 414738, 414738, 414738, 414738, 10033932, 10033932, 24850188, 24850188],
  #[798720, 798720, 611328, 799435, 6144, 792588, 611334, 18422540, 6144, 612376, 611352, 732940, 6144, 792588, 611334, 18422540, 6144, 798726, 611334, 18422540, 6144, 792588, 611334, 18422540, 6144, 792588, 611334, 18422540, 6144, 792588, 611334, 18422540],
  #[798720, 798720, 611328, 799435, 792576, 792588, 798278, 18422540, 414720, 612376, 414738, 732940, 792588, 792588, 18422540, 18422540, 595968, 798726, 611334, 18422540, 595992, 792588, 569094, 18422540, 409618, 792588, 770630, 18422540, 792588, 792588, 18422540, 18422540],
  #[798720, 798720, 611328, 799435, 792576, 792588, 611334, 18422540, 414720, 414744, 611352, 732940, 578584, 760588, 611334, 23829260, 595968, 613126, 611334, 18422540, 595992, 596748, 611334, 18422540, 596747, 10033932, 611334, 16461580, 611334, 10033932, 611334, 17346310],
  #[798720, 798720, 611328, 799435, 792576, 792588, 798278, 18422540, 414720, 414744, 414738, 732940, 760588, 760588, 23829260, 23829260, 595968, 613126, 611334, 18422540, 595992, 596748, 569094, 18422540, 596720, 10033932, 770630, 16461580, 10033932, 10033932, 4763398, 320412428]
]

def rule (x y : Nat) := (entries[y]?.getD #[])[x]?.getD 0

private def checkRow (y : Nat) := (List.range 32).all fun x => (x == 0 && y == 0) || certifies x y (rule x y)

private theorem row0 : checkRow 0 = true := by decide +kernel
private theorem row1 : checkRow 1 = true := by decide +kernel
private theorem row2 : checkRow 2 = true := by decide +kernel
private theorem row3 : checkRow 3 = true := by decide +kernel
private theorem row4 : checkRow 4 = true := by decide +kernel
private theorem row5 : checkRow 5 = true := by decide +kernel
private theorem row6 : checkRow 6 = true := by decide +kernel
private theorem row7 : checkRow 7 = true := by decide +kernel
private theorem row8 : checkRow 8 = true := by decide +kernel
private theorem row9 : checkRow 9 = true := by decide +kernel
private theorem row10 : checkRow 10 = true := by decide +kernel
private theorem row11 : checkRow 11 = true := by decide +kernel
private theorem row12 : checkRow 12 = true := by decide +kernel
private theorem row13 : checkRow 13 = true := by decide +kernel
private theorem row14 : checkRow 14 = true := by decide +kernel
private theorem row15 : checkRow 15 = true := by decide +kernel
private theorem row16 : checkRow 16 = true := by decide +kernel
private theorem row17 : checkRow 17 = true := by decide +kernel
private theorem row18 : checkRow 18 = true := by decide +kernel
private theorem row19 : checkRow 19 = true := by decide +kernel
private theorem row20 : checkRow 20 = true := by decide +kernel
private theorem row21 : checkRow 21 = true := by decide +kernel
private theorem row22 : checkRow 22 = true := by decide +kernel
private theorem row23 : checkRow 23 = true := by decide +kernel
private theorem row24 : checkRow 24 = true := by decide +kernel
private theorem row25 : checkRow 25 = true := by decide +kernel
private theorem row26 : checkRow 26 = true := by decide +kernel
private theorem row27 : checkRow 27 = true := by decide +kernel
private theorem row28 : checkRow 28 = true := by decide +kernel
private theorem row29 : checkRow 29 = true := by decide +kernel
private theorem row30 : checkRow 30 = true := by decide +kernel
private theorem row31 : checkRow 31 = true := by decide +kernel

private theorem rows (y : Fin 32) : checkRow y.val = true := by
  fin_cases y
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31

/-- For every nonempty pair of contact masks there are legal virtual matchings
and at most two specified exclusions. Every respecting binary labelling and
legally selected pair of occupations has an unoccupied unlike-labelled edge. -/
theorem markPentagon (x y : Fin 32) (nonempty : x.val ≠ 0 ∨ y.val ≠ 0) :
    ∃ c, legal x.val y.val c = true ∧ ∀ (j : Fin 32) (a b : Fin 6),
      admissible x.val y.val c a.val b.val = true →
      (∀ i < 4, respects j (digit c i)) →
      ∃ t < 5, freeEdge a.val b.val t = true ∧ j.val.testBit t ≠ j.val.testBit ((t+1)%5) := by
  let c := rule x.val y.val
  have row := rows y
  unfold checkRow at row
  have hx := List.all_eq_true.mp row x.val (List.mem_range.mpr x.isLt)
  have cert : certifies x.val y.val c = true := by
    change ((x.val == 0 && y.val == 0) || certifies x.val y.val c) = true at hx
    rcases nonempty with h | h <;> simpa [h] using hx
  unfold certifies at cert
  rw [Bool.and_eq_true] at cert
  obtain ⟨legalRule, options⟩ := cert
  refine ⟨c, legalRule, ?_⟩
  intro j a b permitted respectsAll
  have aa := List.all_eq_true.mp options a.val (List.mem_range.mpr a.isLt)
  have bb := List.all_eq_true.mp aa b.val (List.mem_range.mpr b.isLt)
  have contained : (allowed c &&& rimMask a.val b.val (List.range 5)) = allowed c := by
    change (!admissible x.val y.val c a.val b.val || _ == _) = true at bb
    simpa [permitted] using bb
  have bits : (allowed c).testBit j.val = true := by
    simp only [allowed, Nat.testBit_and, Bool.and_eq_true, respectsSpec]
    exact ⟨⟨⟨respectsAll 0 (by decide), respectsAll 1 (by decide)⟩, respectsAll 2 (by decide)⟩,
      respectsAll 3 (by decide)⟩
  have mem := congrArg (fun m : Nat => m.testBit j.val) contained
  simp [Nat.testBit_and, bits] at mem
  obtain ⟨t, ht, free, diff⟩ := (rimSpec a.val b.val j (List.range 5)
    (fun i h => List.mem_range.mp h)).mp mem
  exact ⟨t, List.mem_range.mp ht, free, diff⟩

#print axioms PlanarTotal.Pentagon.markPentagon

end PlanarTotal.Pentagon
