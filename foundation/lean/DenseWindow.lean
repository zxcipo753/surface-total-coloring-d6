module

public import Mathlib.Tactic

@[expose] public section

/- Finite certificates for the dense six-site windows of the marking argument.
   A word uses two bits per site, in cyclic order starting at the low end.
   A slot 2*i+h means a mark of hue h at site i. -/
namespace PlanarTotal.DenseWindow

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def contact (w slot : Nat) : Bool := w.testBit slot

def dense (w : Nat) : Bool :=
  (List.range 5).all fun i => ((w >>> (2*i)) &&& 15) != 0

def sameGroup (w a b : Nat) : Bool :=
  let lo := min (a / 2) (b / 2)
  let hi := max (a / 2) (b / 2)
  a % 2 == b % 2 && (List.range 4).all fun j =>
    let k := j + 1
    !(lo < k && k + 1 < hi) || contact w (2*k + a%2) || contact w (2*(k+1) + a%2)

/-- All ways to cover a specified rim matching, choosing one contact at an end
of each edge and never choosing the same contact group twice. -/
def covers (w : Nat) : List Nat → List (List Nat)
  | [] => [[]]
  | t :: ts => (covers w ts).flatMap fun chosen =>
    ((List.range 4).map (fun j => 2*t+j)).filterMap fun a =>
      if contact w a && chosen.all (fun b => a == b || !sameGroup w a b)
      then some (a :: chosen) else none

/-- A nonzero pair code names two slots, each in [0,12). -/
def pairA (c : Nat) := (c-1) % 12
def pairB (c : Nat) := (c-1) / 12

def pairLegal (w c : Nat) : Bool := c == 0 ||
  (c ≤ 144 && contact w (pairA c) && contact w (pairB c) &&
   !(sameGroup w (pairA c) (pairB c)) && (pairA c)/2 != (pairB c)/2)

def blocked (chosen : List Nat) (c : Nat) : Bool :=
  c != 0 && chosen.contains (pairA c) && chosen.contains (pairB c)

def tails (c : Nat) := (List.range 5).filter fun t => c.testBit t

def certifies (w c : Nat) : Bool :=
  let m := c % 32
  let a := (c / 32) % 256
  let b := (c / 32) / 256
  m != 0 && (m &&& (m >>> 1)) == 0 &&
  (tails m).all (fun t => ((w >>> (2*t)) &&& 15) != 0) &&
  pairLegal w a && pairLegal w b &&
  (covers w (tails m)).all (fun s => blocked s a || blocked s b)

def shift (w letter : Nat) := w / 4 + 1024 * letter

def entries : Array (Array Nat) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 40, 40, 20, 20, 40, 40, 80, 80, 80, 80, 80, 80, 80, 80, 0, 7828, 20, 7828, 8084, 8912, 8084, 8912, 20, 7828, 20, 7828, 8084, 8912, 8084, 8912, 0, 36, 84, 84, 36, 36, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 20, 20, 40, 40, 80, 80, 80, 80, 80, 80, 80, 80, 0, 20, 40, 40, 20, 20, 40, 40, 80, 80, 80, 80, 80, 80, 80, 80, 0, 12484, 84, 8904, 36, 36, 84, 84, 84, 8912, 84, 8912, 84, 84, 84, 84, 0, 36, 84, 84, 36, 36, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 11156, 12744, 12744, 12744, 20, 10900, 20, 10900, 11156, 11984, 11156, 11984, 0, 68, 72, 72, 68, 68, 72, 72, 84, 84, 84, 84, 84, 84, 84, 84, 0, 12484, 20, 8872, 12740, 3256516, 12756, 2273736, 20, 12500, 20, 12500, 12756, 3056336, 12756, 3056336, 0, 68, 84, 84, 68, 68, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 68, 68, 72, 72, 84, 5832, 84, 5832, 84, 84, 84, 84, 0, 68, 72, 72, 68, 68, 72, 72, 84, 84, 84, 84, 84, 84, 84, 84, 0, 12484, 84, 8904, 68, 68, 84, 84, 84, 12500, 84, 12500, 84, 84, 84, 84, 0, 68, 84, 84, 68, 68, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 2196, 2196, 20, 20, 2196, 2196, 5268, 5268, 14544, 14544, 5268, 5268, 14544, 14544, 0, 40, 20, 40, 80, 80, 80, 80, 20, 40, 20, 40, 80, 80, 80, 80, 0, 84, 36, 84, 84, 84, 84, 84, 36, 84, 36, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 20, 20, 2452, 2452, 5524, 14408, 14408, 14408, 5524, 5524, 14800, 14800, 0, 20, 14148, 14504, 20, 20, 14164, 14164, 14404, 14420, 3684164, 3717192, 14420, 14420, 3782864, 3782864, 0, 72, 68, 72, 84, 84, 84, 84, 68, 72, 68, 72, 84, 84, 84, 84, 0, 84, 68, 84, 84, 84, 84, 84, 68, 84, 68, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 80, 80, 80, 80, 20, 40, 20, 40, 80, 80, 80, 80, 0, 84, 14148, 14536, 84, 84, 14544, 14544, 36, 84, 36, 84, 84, 84, 84, 84, 0, 40, 20, 40, 80, 80, 80, 80, 20, 40, 20, 40, 80, 80, 80, 80, 0, 84, 36, 84, 84, 84, 84, 84, 36, 84, 36, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 84, 84, 14280, 14280, 68, 72, 68, 72, 84, 84, 84, 84, 0, 84, 14148, 14536, 84, 84, 14164, 14164, 68, 84, 68, 84, 84, 84, 84, 84, 0, 72, 68, 72, 84, 84, 84, 84, 68, 72, 68, 72, 84, 84, 84, 84, 0, 84, 68, 84, 84, 84, 84, 84, 68, 84, 68, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 2196, 2196, 20, 20, 2196, 2196, 5268, 5268, 14544, 14544, 5268, 5268, 14544, 14544, 0, 7828, 20, 7828, 8084, 8912, 8084, 8912, 20, 7828, 20, 7828, 8084, 8912, 8084, 8912, 0, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 20, 20, 2452, 2452, 5524, 14800, 14800, 14800, 5524, 5524, 14800, 14800, 0, 20, 14504, 14504, 20, 20, 14164, 14164, 14420, 14420, 3782864, 3782864, 14420, 14420, 3782864, 3782864, 0, 8904, 84, 8904, 84, 84, 84, 84, 84, 2266824, 84, 2266824, 84, 84, 84, 84, 0, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 11156, 11984, 11984, 11984, 20, 10900, 20, 10900, 11156, 11984, 11156, 11984, 0, 84, 14536, 14536, 84, 84, 3717064, 3717064, 84, 84, 84, 84, 84, 84, 84, 84, 0, 8872, 20, 8872, 12756, 3056336, 12756, 3056336, 20, 12500, 20, 12500, 12756, 3056336, 12756, 3056336, 0, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 84, 84, 14280, 14280, 84, 5832, 84, 5832, 84, 84, 84, 84, 0, 84, 14536, 14536, 84, 84, 3717064, 3717064, 84, 84, 84, 84, 84, 84, 84, 84, 0, 8904, 84, 8904, 84, 84, 84, 84, 84, 2266824, 84, 2266824, 84, 84, 84, 84, 0, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 20, 20, 40, 40, 80, 80, 80, 80, 80, 80, 80, 80, 0, 20, 40, 40, 20, 20, 40, 40, 80, 80, 80, 80, 80, 80, 80, 80, 0, 9380, 84, 8616, 36, 36, 84, 84, 84, 9168, 84, 9168, 84, 84, 84, 84, 0, 36, 84, 84, 36, 36, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 11156, 11176, 11176, 11176, 20, 40, 20, 40, 11156, 11176, 11156, 11176, 0, 10900, 11044, 11432, 11156, 12244, 2861860, 2927528, 36, 10916, 36, 10916, 11172, 2861732, 11172, 2861732, 0, 40, 20, 40, 11172, 11176, 11172, 11176, 20, 40, 20, 40, 11172, 11176, 11172, 11176, 0, 10916, 36, 10916, 11172, 2861732, 11172, 2861732, 36, 10916, 36, 10916, 11172, 2861732, 11172, 2861732],
  #[0, 0, 0, 0, 68, 68, 72, 72, 84, 5544, 84, 5544, 84, 84, 84, 84, 0, 68, 72, 72, 68, 68, 72, 72, 84, 84, 84, 84, 84, 84, 84, 84, 0, 15556, 84, 8616, 68, 68, 84, 84, 84, 15572, 84, 15572, 84, 84, 84, 84, 0, 68, 84, 84, 68, 68, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 40, 40, 20, 20, 40, 40, 80, 80, 80, 80, 80, 80, 80, 80, 0, 7828, 20, 7828, 8084, 2072212, 8084, 2072212, 20, 7828, 20, 7828, 8084, 2072212, 8084, 2072212, 0, 36, 84, 84, 36, 36, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 20, 20, 40, 40, 80, 80, 80, 80, 80, 80, 80, 80, 0, 20, 40, 40, 20, 20, 40, 40, 80, 80, 80, 80, 80, 80, 80, 80, 0, 7892, 84, 7892, 36, 36, 84, 84, 84, 7892, 84, 7892, 84, 84, 84, 84, 0, 36, 84, 84, 36, 36, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 11156, 2861716, 2861844, 3255208, 20, 10900, 20, 10900, 11156, 2861716, 11156, 2861716, 0, 68, 72, 72, 68, 68, 72, 72, 84, 84, 84, 84, 84, 84, 84, 84, 0, 8872, 20, 8872, 2858900, 1, 2858900, 1, 20, 2793108, 20, 2793108, 2858900, 1, 2858900, 1, 0, 68, 84, 84, 68, 68, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 68, 68, 72, 72, 84, 10964, 84, 10964, 84, 84, 84, 84, 0, 68, 72, 72, 68, 68, 72, 72, 84, 84, 84, 84, 84, 84, 84, 84, 0, 3977412, 84, 2269608, 68, 68, 84, 84, 84, 3977428, 84, 3977428, 84, 84, 84, 84, 0, 68, 84, 84, 68, 68, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 2196, 2196, 20, 20, 2196, 2196, 5268, 5268, 1345684, 1345684, 5268, 5268, 1345684, 1345684, 0, 40, 20, 40, 8084, 14248, 8084, 14248, 20, 40, 20, 40, 8084, 14248, 8084, 14248, 0, 7828, 36, 13988, 8084, 9172, 14244, 3651236, 36, 13988, 36, 13988, 14244, 3651236, 14244, 3651236],
  #[0, 0, 0, 0, 20, 20, 2452, 2452, 5524, 14800, 14800, 14800, 5524, 5524, 14800, 14800, 0, 20, 14504, 14504, 20, 20, 14164, 14164, 14420, 14420, 3782864, 3782864, 14420, 14420, 3782864, 3782864, 0, 8616, 84, 8616, 84, 84, 84, 84, 84, 2201000, 84, 2201000, 84, 84, 84, 84, 0, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 11156, 12240, 12240, 12240, 20, 40, 20, 40, 11156, 12240, 11156, 12240, 0, 10900, 2820244, 3714216, 11156, 12244, 3115220, 569300, 36, 1354388, 36, 3582628, 1354644, 4108244, 3648420, 4108244, 0, 40, 20, 40, 15828, 3648424, 15828, 3648424, 20, 40, 20, 40, 15828, 3648424, 15828, 3648424, 0, 15572, 36, 3582628, 15828, 4046036, 3648420, 2, 36, 3582628, 36, 3582628, 3648420, 2, 3648420, 2],
  #[0, 0, 0, 0, 84, 84, 14280, 14280, 84, 5544, 84, 5544, 84, 84, 84, 84, 0, 84, 14536, 14536, 84, 84, 3717064, 3717064, 84, 84, 84, 84, 84, 84, 84, 84, 0, 8616, 84, 8616, 84, 84, 84, 84, 84, 2201000, 84, 2201000, 84, 84, 84, 84, 0, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 2196, 2196, 20, 20, 2196, 2196, 5268, 5268, 14544, 14544, 5268, 5268, 14544, 14544, 0, 7828, 20, 7828, 8084, 2072212, 8084, 2072212, 20, 7828, 20, 7828, 8084, 2072212, 8084, 2072212, 0, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 20, 20, 2452, 2452, 5524, 14800, 14800, 14800, 5524, 5524, 14800, 14800, 0, 20, 14504, 14504, 20, 20, 14164, 14164, 14420, 14420, 3782864, 3782864, 14420, 14420, 3782864, 3782864, 0, 2399892, 84, 2269608, 84, 84, 84, 84, 84, 2399956, 84, 2399956, 84, 84, 84, 84, 0, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 11156, 2861716, 2861844, 3124944, 20, 10900, 20, 10900, 11156, 2861716, 11156, 2861716, 0, 84, 14536, 14536, 84, 84, 3717064, 3717064, 84, 84, 84, 84, 84, 84, 84, 84, 0, 8872, 20, 8872, 2858900, 2, 2858900, 2, 20, 2793108, 20, 2793108, 2858900, 2, 2858900, 2, 0, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 84, 84, 14280, 14280, 84, 1480104, 84, 1480104, 84, 84, 84, 84, 0, 84, 14536, 14536, 84, 84, 3717064, 3717064, 84, 84, 84, 84, 84, 84, 84, 84, 0, 2269608, 84, 2269608, 84, 84, 84, 84, 84, 1, 84, 1, 84, 84, 84, 84, 0, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 20, 20, 40, 40, 5524, 5544, 5544, 5544, 5524, 5524, 5544, 5544, 0, 20, 40, 40, 20, 20, 40, 40, 5540, 5540, 5544, 5544, 5540, 5540, 5544, 5544, 0, 9380, 2452, 8616, 36, 36, 2468, 2468, 5524, 1418404, 17876, 2201000, 5540, 5540, 1411492, 1411492, 0, 36, 2468, 2468, 36, 36, 2468, 2468, 5540, 5540, 1411492, 1411492, 5540, 5540, 1411492, 1411492],
  #[0, 0, 0, 0, 80, 80, 80, 80, 20, 40, 20, 40, 80, 80, 80, 80, 0, 84, 11044, 11432, 84, 84, 17616, 17616, 36, 84, 36, 84, 84, 84, 84, 84, 0, 40, 20, 40, 80, 80, 80, 80, 20, 40, 20, 40, 80, 80, 80, 80, 0, 84, 36, 84, 84, 84, 84, 84, 36, 84, 36, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 84, 84, 11176, 11176, 68, 72, 68, 72, 84, 84, 84, 84, 0, 84, 17220, 11432, 84, 84, 17236, 17236, 68, 84, 68, 84, 84, 84, 84, 84, 0, 72, 68, 72, 84, 84, 84, 84, 68, 72, 68, 72, 84, 84, 84, 84, 0, 84, 68, 84, 84, 84, 84, 84, 68, 84, 68, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 40, 40, 20, 20, 40, 40, 5268, 5268, 5800, 5800, 5268, 5268, 5800, 5800, 0, 7828, 20, 7828, 8084, 2072212, 8084, 2072212, 20, 7828, 20, 7828, 8084, 2072212, 8084, 2072212, 0, 36, 2196, 2724, 36, 36, 2724, 2724, 5268, 5796, 17620, 1477284, 5796, 5796, 1477284, 1477284],
  #[0, 0, 0, 0, 20, 20, 40, 40, 5524, 17872, 17872, 17872, 5524, 5524, 17872, 17872, 0, 20, 40, 40, 20, 20, 40, 40, 17492, 17492, 1480104, 1480104, 17492, 17492, 1480104, 1480104, 0, 2399892, 2452, 2269608, 36, 36, 2066836, 690596, 5524, 4562644, 17876, 4562644, 1417108, 1480100, 2082260, 4572500, 0, 36, 17236, 690596, 36, 36, 690596, 690596, 17492, 1480100, 4572372, 2, 1480100, 1480100, 2, 2],
  #[0, 0, 0, 0, 11156, 11984, 11984, 11984, 20, 10900, 20, 10900, 11156, 11984, 11156, 11984, 0, 84, 11432, 11432, 84, 84, 2927528, 2927528, 84, 84, 84, 84, 84, 84, 84, 84, 0, 8872, 20, 8872, 12756, 3056336, 12756, 3056336, 20, 12500, 20, 12500, 12756, 3056336, 12756, 3056336, 0, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 84, 84, 11176, 11176, 84, 5832, 84, 5832, 84, 84, 84, 84, 0, 84, 11432, 11432, 84, 84, 2927528, 2927528, 84, 84, 84, 84, 84, 84, 84, 84, 0, 8904, 84, 8904, 84, 84, 84, 84, 84, 2266824, 84, 2266824, 84, 84, 84, 84, 0, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 2196, 2196, 20, 20, 2196, 2196, 5268, 5268, 1345684, 1345684, 5268, 5268, 1345684, 1345684, 0, 40, 20, 40, 80, 80, 80, 80, 20, 40, 20, 40, 80, 80, 80, 80, 0, 84, 36, 84, 84, 84, 84, 84, 36, 84, 36, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 20, 20, 2452, 2452, 5524, 1418388, 1411476, 3675560, 5524, 5524, 1411476, 1411476, 0, 20, 14504, 14504, 20, 20, 624788, 624788, 1414292, 1414292, 1, 1, 1414292, 1414292, 1, 1, 0, 72, 68, 72, 84, 84, 84, 84, 68, 72, 68, 72, 84, 84, 84, 84, 0, 84, 68, 84, 84, 84, 84, 84, 68, 84, 68, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 80, 80, 80, 80, 20, 40, 20, 40, 80, 80, 80, 80, 0, 84, 2260, 2260, 84, 84, 2260, 2260, 36, 84, 36, 84, 84, 84, 84, 84, 0, 40, 20, 40, 80, 80, 80, 80, 20, 40, 20, 40, 80, 80, 80, 80, 0, 84, 36, 84, 84, 84, 84, 84, 36, 84, 36, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 84, 84, 2516, 2516, 68, 72, 68, 72, 84, 84, 84, 84, 0, 84, 4405060, 3714216, 84, 84, 624852, 624852, 68, 84, 68, 84, 84, 84, 84, 84, 0, 72, 68, 72, 84, 84, 84, 84, 68, 72, 68, 72, 84, 84, 84, 84, 0, 84, 68, 84, 84, 84, 84, 84, 68, 84, 68, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 2196, 2196, 20, 20, 2196, 2196, 5268, 5268, 1345684, 1345684, 5268, 5268, 1345684, 1345684, 0, 7828, 20, 7828, 8084, 8912, 8084, 8912, 20, 7828, 20, 7828, 8084, 8912, 8084, 8912, 0, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 20, 20, 2452, 2452, 5524, 1418388, 1411476, 4569552, 5524, 5524, 1411476, 1411476, 0, 20, 14504, 14504, 20, 20, 624788, 624788, 1414292, 1414292, 2, 2, 1414292, 1414292, 2, 2, 0, 8904, 84, 8904, 84, 84, 84, 84, 84, 2266824, 84, 2266824, 84, 84, 84, 84, 0, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 11156, 11984, 11984, 11984, 20, 10900, 20, 10900, 11156, 11984, 11156, 11984, 0, 84, 2820244, 3714216, 84, 84, 690388, 690388, 84, 84, 84, 84, 84, 84, 84, 84, 0, 8872, 20, 8872, 12756, 3056336, 12756, 3056336, 20, 12500, 20, 12500, 12756, 3056336, 12756, 3056336, 0, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 84, 84, 3648424, 3648424, 84, 5832, 84, 5832, 84, 84, 84, 84, 0, 84, 3714216, 3714216, 84, 84, 1, 1, 84, 84, 84, 84, 84, 84, 84, 84, 0, 8904, 84, 8904, 84, 84, 84, 84, 84, 2266824, 84, 2266824, 84, 84, 84, 84, 0, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 20, 20, 40, 40, 5524, 5544, 5544, 5544, 5524, 5524, 5544, 5544, 0, 20, 40, 40, 20, 20, 40, 40, 5540, 5540, 5544, 5544, 5540, 5540, 5544, 5544, 0, 9380, 2452, 8616, 36, 36, 2468, 2468, 5524, 1418404, 17876, 2201000, 5540, 5540, 1411492, 1411492, 0, 36, 2468, 2468, 36, 36, 2468, 2468, 5540, 5540, 1411492, 1411492, 5540, 5540, 1411492, 1411492],
  #[0, 0, 0, 0, 11156, 11176, 11176, 11176, 20, 40, 20, 40, 11156, 11176, 11156, 11176, 0, 10900, 11044, 11432, 11156, 12244, 2861860, 2927528, 36, 10916, 36, 10916, 11172, 2861732, 11172, 2861732, 0, 40, 20, 40, 11172, 11176, 11172, 11176, 20, 40, 20, 40, 11172, 11176, 11172, 11176, 0, 10916, 36, 10916, 11172, 2861732, 11172, 2861732, 36, 10916, 36, 10916, 11172, 2861732, 11172, 2861732],
  #[0, 0, 0, 0, 84, 84, 11176, 11176, 84, 5544, 84, 5544, 84, 84, 84, 84, 0, 84, 11432, 11432, 84, 84, 2927528, 2927528, 84, 84, 84, 84, 84, 84, 84, 84, 0, 8616, 84, 8616, 84, 84, 84, 84, 84, 2201000, 84, 2201000, 84, 84, 84, 84, 0, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 40, 40, 20, 20, 40, 40, 5268, 5268, 5800, 5800, 5268, 5268, 5800, 5800, 0, 7828, 20, 7828, 8084, 2072212, 8084, 2072212, 20, 7828, 20, 7828, 8084, 2072212, 8084, 2072212, 0, 36, 2196, 2724, 36, 36, 2724, 2724, 5268, 5796, 17620, 1477284, 5796, 5796, 1477284, 1477284],
  #[0, 0, 0, 0, 20, 20, 40, 40, 5524, 17872, 17872, 17872, 5524, 5524, 17872, 17872, 0, 20, 40, 40, 20, 20, 40, 40, 17492, 17492, 1480104, 1480104, 17492, 17492, 1480104, 1480104, 0, 2399892, 2452, 2269608, 36, 36, 2066836, 690596, 5524, 4562644, 17876, 4562644, 1417108, 1480100, 2082260, 4572500, 0, 36, 17236, 690596, 36, 36, 690596, 690596, 17492, 1480100, 4572372, 3, 1480100, 1480100, 3, 3],
  #[0, 0, 0, 0, 11156, 2861716, 2861844, 3255208, 20, 10900, 20, 10900, 11156, 2861716, 11156, 2861716, 0, 84, 11432, 11432, 84, 84, 2927528, 2927528, 84, 84, 84, 84, 84, 84, 84, 84, 0, 8872, 20, 8872, 2858900, 1, 2858900, 1, 20, 2793108, 20, 2793108, 2858900, 1, 2858900, 1, 0, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 84, 84, 11176, 11176, 84, 1480104, 84, 1480104, 84, 84, 84, 84, 0, 84, 11432, 11432, 84, 84, 2927528, 2927528, 84, 84, 84, 84, 84, 84, 84, 84, 0, 2269608, 84, 2269608, 84, 84, 84, 84, 84, 1, 84, 1, 84, 84, 84, 84, 0, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 2196, 2196, 20, 20, 2196, 2196, 5268, 5268, 1345684, 1345684, 5268, 5268, 1345684, 1345684, 0, 40, 20, 40, 8084, 14248, 8084, 14248, 20, 40, 20, 40, 8084, 14248, 8084, 14248, 0, 7828, 36, 13988, 8084, 9172, 14244, 3651236, 36, 13988, 36, 13988, 14244, 3651236, 14244, 3651236],
  #[0, 0, 0, 0, 20, 20, 2452, 2452, 5524, 1418388, 1411476, 3675560, 5524, 5524, 1411476, 1411476, 0, 20, 14504, 14504, 20, 20, 624788, 624788, 1414292, 1414292, 1, 1, 1414292, 1414292, 1, 1, 0, 8616, 84, 8616, 84, 84, 84, 84, 84, 2201000, 84, 2201000, 84, 84, 84, 84, 0, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 11156, 12240, 12240, 12240, 20, 40, 20, 40, 11156, 12240, 11156, 12240, 0, 10900, 2820244, 3714216, 11156, 12244, 3115220, 569300, 36, 1354388, 36, 3582628, 1354644, 4108244, 3648420, 4108244, 0, 40, 20, 40, 15828, 3648424, 15828, 3648424, 20, 40, 20, 40, 15828, 3648424, 15828, 3648424, 0, 15572, 36, 3582628, 15828, 4046036, 3648420, 3, 36, 3582628, 36, 3582628, 3648420, 3, 3648420, 3],
  #[0, 0, 0, 0, 84, 84, 3648424, 3648424, 84, 5544, 84, 5544, 84, 84, 84, 84, 0, 84, 3714216, 3714216, 84, 84, 1, 1, 84, 84, 84, 84, 84, 84, 84, 84, 0, 8616, 84, 8616, 84, 84, 84, 84, 84, 2201000, 84, 2201000, 84, 84, 84, 84, 0, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 2196, 2196, 20, 20, 2196, 2196, 5268, 5268, 1345684, 1345684, 5268, 5268, 1345684, 1345684, 0, 7828, 20, 7828, 8084, 2072212, 8084, 2072212, 20, 7828, 20, 7828, 8084, 2072212, 8084, 2072212, 0, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 20, 20, 2452, 2452, 5524, 1418388, 1411476, 4569552, 5524, 5524, 1411476, 1411476, 0, 20, 14504, 14504, 20, 20, 624788, 624788, 1414292, 1414292, 2, 2, 1414292, 1414292, 2, 2, 0, 2399892, 84, 2269608, 84, 84, 84, 84, 84, 2399956, 84, 2399956, 84, 84, 84, 84, 0, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 11156, 2861716, 2861844, 3124944, 20, 10900, 20, 10900, 11156, 2861716, 11156, 2861716, 0, 84, 2820244, 3714216, 84, 84, 2820308, 2820308, 84, 84, 84, 84, 84, 84, 84, 84, 0, 8872, 20, 8872, 2858900, 2, 2858900, 2, 20, 2793108, 20, 2793108, 2858900, 2, 2858900, 2, 0, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84],
  #[0, 0, 0, 0, 84, 84, 3648424, 3648424, 84, 1480104, 84, 1480104, 84, 84, 84, 84, 0, 84, 3714216, 3714216, 84, 84, 1, 1, 84, 84, 84, 84, 84, 84, 84, 84, 0, 2269608, 84, 2269608, 84, 84, 84, 84, 84, 1, 84, 1, 84, 84, 84, 84, 0, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84, 84]
]

def entry (w : Nat) : Nat := (entries[w / 64]?.getD #[])[w % 64]?.getD 0
def rank (w : Nat) : Nat := entry w % 4
def rule (w : Nat) : Nat := entry w / 4

def localTest (w : Nat) : Bool :=
  !dense w || certifies w (rule w) || (rank w > 0 && (List.range 4).all fun a =>
     rank (shift w a) < rank w)

private def checkRow (i : Nat) := (List.range 64).all fun j => localTest (64*i+j)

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
private theorem row32 : checkRow 32 = true := by decide +kernel
private theorem row33 : checkRow 33 = true := by decide +kernel
private theorem row34 : checkRow 34 = true := by decide +kernel
private theorem row35 : checkRow 35 = true := by decide +kernel
private theorem row36 : checkRow 36 = true := by decide +kernel
private theorem row37 : checkRow 37 = true := by decide +kernel
private theorem row38 : checkRow 38 = true := by decide +kernel
private theorem row39 : checkRow 39 = true := by decide +kernel
private theorem row40 : checkRow 40 = true := by decide +kernel
private theorem row41 : checkRow 41 = true := by decide +kernel
private theorem row42 : checkRow 42 = true := by decide +kernel
private theorem row43 : checkRow 43 = true := by decide +kernel
private theorem row44 : checkRow 44 = true := by decide +kernel
private theorem row45 : checkRow 45 = true := by decide +kernel
private theorem row46 : checkRow 46 = true := by decide +kernel
private theorem row47 : checkRow 47 = true := by decide +kernel
private theorem row48 : checkRow 48 = true := by decide +kernel
private theorem row49 : checkRow 49 = true := by decide +kernel
private theorem row50 : checkRow 50 = true := by decide +kernel
private theorem row51 : checkRow 51 = true := by decide +kernel
private theorem row52 : checkRow 52 = true := by decide +kernel
private theorem row53 : checkRow 53 = true := by decide +kernel
private theorem row54 : checkRow 54 = true := by decide +kernel
private theorem row55 : checkRow 55 = true := by decide +kernel
private theorem row56 : checkRow 56 = true := by decide +kernel
private theorem row57 : checkRow 57 = true := by decide +kernel
private theorem row58 : checkRow 58 = true := by decide +kernel
private theorem row59 : checkRow 59 = true := by decide +kernel
private theorem row60 : checkRow 60 = true := by decide +kernel
private theorem row61 : checkRow 61 = true := by decide +kernel
private theorem row62 : checkRow 62 = true := by decide +kernel
private theorem row63 : checkRow 63 = true := by decide +kernel

private theorem rows (i : Fin 64) : checkRow i.val = true := by
  fin_cases i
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
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57
  · exact row58
  · exact row59
  · exact row60
  · exact row61
  · exact row62
  · exact row63

private theorem step {w : Nat} (hw : w < 4096) (hd : dense w = true) :
    certifies w (rule w) = true ∨
    (0 < rank w ∧ ∀ a < 4, rank (shift w a) < rank w) := by
  have hdv : w / 64 < 64 := by omega
  have hmod : w % 64 ∈ List.range 64 := List.mem_range.mpr (by omega)
  have row := rows ⟨w / 64, hdv⟩
  unfold checkRow at row
  have h := List.all_eq_true.mp row (w % 64) hmod
  have eq : 64 * (w / 64) + w % 64 = w := by omega
  change localTest (64 * (w / 64) + w % 64) = true at h
  rw [eq] at h
  simpa [localTest, hd, List.all_eq_true] using h

/-- Among any four consecutive dense windows, some rule has a vertex-disjoint
rim matching and at most two exclusions that hit every admissible cover. -/
theorem oneOfFour {w a b c : Nat} (hw : w < 4096) (ha : a < 4) (hb : b < 4) (hc : c < 4)
    (d₀ : dense w = true) (d₁ : dense (shift w a) = true)
    (d₂ : dense (shift (shift w a) b) = true) (d₃ : dense (shift (shift (shift w a) b) c) = true) :
    let x := shift w a
    let y := shift x b
    let z := shift y c
    certifies w (rule w) = true ∨ certifies x (rule x) = true ∨
      certifies y (rule y) = true ∨ certifies z (rule z) = true := by
  dsimp only
  have bound {u l : Nat} (hu : u < 4096) (hl : l < 4) : shift u l < 4096 := by
    unfold shift; omega
  rcases step hw d₀ with yes | ⟨_, h₀⟩
  · exact Or.inl yes
  rcases step (bound hw ha) d₁ with yes | ⟨_, h₁⟩
  · exact Or.inr (Or.inl yes)
  rcases step (bound (bound hw ha) hb) d₂ with yes | ⟨_, h₂⟩
  · exact Or.inr (Or.inr (Or.inl yes))
  rcases step (bound (bound (bound hw ha) hb) hc) d₃ with yes | ⟨pos, _⟩
  · exact Or.inr (Or.inr (Or.inr yes))
  have t₀ := h₀ a ha
  have t₁ := h₁ b hb
  have t₂ := h₂ c hc
  have less : rank w < 4 := Nat.mod_lt _ (by decide : 0 < 4)
  omega

/-- The cover obligation of any accepted certificate, with its two named exclusions. -/
theorem hitsEveryCover {w c : Nat} (hc : certifies w c = true) {s : List Nat}
    (hs : s ∈ covers w (tails (c % 32))) :
    blocked s ((c / 32) % 256) = true ∨ blocked s (c / 32 / 256) = true := by
  simp only [certifies, Bool.and_eq_true] at hc
  have h := List.all_eq_true.mp hc.2 s hs
  simpa using h

#print axioms PlanarTotal.DenseWindow.oneOfFour
#print axioms PlanarTotal.DenseWindow.hitsEveryCover


private theorem coveringChoice {w : Nat} {occ : Nat → Prop}
    (present : ∀ a, occ a → contact w a = true)
    (unique : ∀ a b, occ a → occ b → sameGroup w a b = true → a = b)
    (ts : List Nat) (allHit : ∀ t ∈ ts, ∃ j < 4, occ (2*t+j)) :
    ∃ s ∈ covers w ts, ∀ a ∈ s, occ a := by
  induction ts with
  | nil => exact ⟨[], by simp [covers], by simp⟩
  | cons t ts ih =>
    obtain ⟨s, hs, chosen⟩ := ih (fun i hi => allHit i (List.mem_cons_of_mem _ hi))
    obtain ⟨j, hj, inc⟩ := allHit t (by simp)
    let a := 2*t+j
    have valid : (contact w a && s.all (fun b => a == b || !sameGroup w a b)) = true := by
      rw [Bool.and_eq_true, List.all_eq_true]
      refine ⟨present a inc, ?_⟩
      intro b hb
      by_cases eq : a = b
      · simp [eq]
      · have dis : sameGroup w a b = false := by
          cases val : sameGroup w a b
          · rfl
          · exact False.elim (eq (unique a b inc (chosen b hb) val))
        simp [dis]
    refine ⟨a::s, ?_, ?_⟩
    · simp only [covers, List.mem_flatMap, List.mem_filterMap]
      refine ⟨s, hs, a, ?_, ?_⟩
      · exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
      · simp [valid]
    · intro b hb
      rcases List.mem_cons.mp hb with e | tail
      · exact e ▸ inc
      · exact chosen b tail

/-- Any occupancy using a single slot per contact group and respecting the two
exclusions leaves both sites of a certified matching edge unoccupied. -/
theorem uncoveredRimEdge {w c : Nat} (cert : certifies w c = true) (occ : Nat → Prop)
    (present : ∀ a, occ a → contact w a = true)
    (unique : ∀ a b, occ a → occ b → sameGroup w a b = true → a = b)
    (avoid : ∀ d ∈ [(c/32)%256, c/32/256], d ≠ 0 → ¬(occ (pairA d) ∧ occ (pairB d))) :
    ∃ t ∈ tails (c % 32), ∀ j < 4, ¬occ (2*t+j) := by
  classical
  by_contra! no
  obtain ⟨s, hs, chosen⟩ := coveringChoice present unique _ no
  have dis {d} (hd : d ∈ [(c/32)%256, c/32/256]) (bad : blocked s d = true) : False := by
    simp only [blocked, Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem] at bad
    exact avoid d hd bad.1.1 ⟨chosen _ bad.1.2, chosen _ bad.2⟩
  rcases hitsEveryCover cert hs with left | right
  · exact dis (by simp) left
  · exact dis (by simp) right

#print axioms PlanarTotal.DenseWindow.uncoveredRimEdge


/-- Pack the consecutive symbols of a six-site window from low to high. -/
def pack (s : Nat → Fin 4) (i : Nat) : Nat :=
  (s i).val + 4*(s (i+1)).val + 16*(s (i+2)).val + 64*(s (i+3)).val +
    256*(s (i+4)).val + 1024*(s (i+5)).val

private theorem packBound (s : Nat → Fin 4) (i : Nat) : pack s i < 4096 := by
  have := (s i).isLt; have := (s (i+1)).isLt; have := (s (i+2)).isLt
  have := (s (i+3)).isLt; have := (s (i+4)).isLt; have := (s (i+5)).isLt
  unfold pack; omega

private theorem packNext (s : Nat → Fin 4) (i : Nat) :
    shift (pack s i) (s (i+6)).val = pack s (i+1) := by
  have := (s i).isLt
  simp [pack, shift, Nat.add_assoc]
  omega

private theorem digitPair (s : Nat → Fin 4) (i j : Nat) (hj : j < 5) :
    ((pack s i >>> (2*j)) &&& 15) = (s (i+j)).val + 4*(s (i+(j+1))).val := by
  have := (s i).isLt; have := (s (i+1)).isLt; have := (s (i+2)).isLt
  have := (s (i+3)).isLt; have := (s (i+4)).isLt; have := (s (i+5)).isLt
  rw [show 15 = 2^4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  interval_cases j <;> norm_num [pack] <;> omega

private theorem packDense (s : Nat → Fin 4)
    (touch : ∀ i, (s i).val ≠ 0 ∨ (s (i+1)).val ≠ 0) (i : Nat) : dense (pack s i) = true := by
  unfold dense
  rw [List.all_eq_true]
  intro j hj
  rw [digitPair s i j (List.mem_range.mp hj)]
  have h := touch (i+j)
  simp only [Nat.add_assoc] at h
  simp only [bne_iff_ne]; omega

/-- At every starting site of a dense contact word, the next four windows
contain a certificate. Periodic input gives all finite cycle lengths. -/
theorem windowAlongWord (s : Nat → Fin 4)
    (touch : ∀ i, (s i).val ≠ 0 ∨ (s (i+1)).val ≠ 0) (i : Nat) :
    ∃ j < 4, certifies (pack s (i+j)) (rule (pack s (i+j))) = true := by
  have x := packNext s i
  have y := packNext s (i+1)
  have z := packNext s (i+2)
  simp only [Nat.add_assoc] at y z
  have d := packDense s touch
  have h := oneOfFour (packBound s i) (s (i+6)).isLt (s (i+7)).isLt (s (i+8)).isLt
    (d i) (by rw [x]; exact d _) (by rw [x, y]; exact d _) (by rw [x, y, z]; exact d _)
  dsimp only at h
  rw [x, y, z] at h
  rcases h with a | a | a | a
  · exact ⟨0, by decide, a⟩
  · exact ⟨1, by decide, a⟩
  · exact ⟨2, by decide, a⟩
  · exact ⟨3, by decide, a⟩

/-- A circular six-site window never uses a physical site twice when n ≥ 6. -/
theorem circularSlotsInjective {n : Nat} (hn : 6 ≤ n) (i : Nat) :
    Function.Injective (fun j : Fin 6 => (i+j.val) % n) := by
  intro a b h
  have m : i+a.val ≡ i+b.val [MOD n] := h
  have eq := Nat.ModEq.add_left_cancel' i m
  exact Fin.ext (eq.eq_of_lt_of_lt (lt_of_lt_of_le a.isLt hn) (lt_of_lt_of_le b.isLt hn))

#print axioms PlanarTotal.DenseWindow.windowAlongWord
#print axioms PlanarTotal.DenseWindow.circularSlotsInjective

end PlanarTotal.DenseWindow
