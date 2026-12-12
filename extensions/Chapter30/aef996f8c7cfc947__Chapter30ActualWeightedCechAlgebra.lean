import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Abel

/-! The horizontal contracting formulas for actual locally
supported weights, with no assumption on a cochain's values
away from its true double, triple or quadruple intersections. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped BigOperators
namespace CannasHarness.Smooth.Ch30NativeChern

structure BookFiniteCechWeights {ι B : Type*} (U : ι→Set B) where
  keys : Finset ι
  weight : ι→B→ℝ
  inside : ∀ i∈keys,∀ x : B,weight i x≠0 → x∈U i
  sum_one : ∀ x : B,∑ i∈keys,weight i x=1

variable {ι B A : Type*} [AddCommGroup A] [Module ℝ A]
variable {U : ι→Set B}

def bookCechDeltaZero (b : ι→B→A) (i j : ι) (x : B) : A := b j x-b i x

def bookCechDeltaOne (g : ι→ι→B→A) (i j k : ι) (x : B) : A :=
  g j k x-g i k x+g i j x

def bookCechDeltaTwo (n : ι→ι→ι→B→A) (i j k l : ι) (x : B) : A :=
  n j k l x-n i k l x+n i j l x-n i j k x

def bookCechWeightOne (p : BookFiniteCechWeights U) (g : ι→ι→B→A) (i : ι) (x : B) : A :=
  ∑ k∈p.keys,p.weight k x • g k i x

def bookCechWeightTwo (p : BookFiniteCechWeights U) (n : ι→ι→ι→B→A) (i j : ι) (x : B) : A :=
  ∑ k∈p.keys,p.weight k x • n k i j x

/-- A real Čech 1-cocycle descends by its actual weighted
local primitive; only true triple overlaps are used. -/
theorem book_cech_delta_weight_one_of_cocycle (p : BookFiniteCechWeights U) (g : ι→ι→B→A)
    (h : ∀ i j k x,x∈U i → x∈U j → x∈U k → bookCechDeltaOne g i j k x=0)
    (i j : ι) (x : B) (hi : x∈U i) (hj : x∈U j) :
    bookCechDeltaZero (bookCechWeightOne p g) i j x=g i j x := by
  simp only [bookCechDeltaZero,bookCechWeightOne,←Finset.sum_sub_distrib]
  have hSum : (∑ k∈p.keys,(p.weight k x • g k j x-p.weight k x • g k i x))=
      ∑ k∈p.keys,p.weight k x • g i j x := by
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hz : p.weight k x=0
    · simp [hz]
    · have hc := h k i j x (p.inside k hk x hz) hi hj
      rw [←smul_sub]
      congr 1
      change g i j x-g k j x+g k i x=0 at hc
      calc
        _ = g i j x-(g i j x-g k j x+g k i x) := by abel
        _ = _ := by rw [hc,sub_zero]
  rw [hSum,←Finset.sum_smul,p.sum_one,one_smul]

/-- An integral cocycle after scalar extension has its actual
real 1-cochain lift by weighted descent. -/
theorem book_cech_delta_weight_two_of_cocycle (p : BookFiniteCechWeights U) (n : ι→ι→ι→B→A)
    (h : ∀ i j k l x,x∈U i → x∈U j → x∈U k → x∈U l → bookCechDeltaTwo n i j k l x=0)
    (i j l : ι) (x : B) (hi : x∈U i) (hj : x∈U j) (hl : x∈U l) :
    bookCechDeltaOne (bookCechWeightTwo p n) i j l x=n i j l x := by
  simp only [bookCechDeltaOne,bookCechWeightTwo,
    ←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  have hSum : (∑ k∈p.keys,((p.weight k x • n k j l x-p.weight k x • n k i l x)+
        p.weight k x • n k i j x)) = ∑ k∈p.keys,p.weight k x • n i j l x := by
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hz : p.weight k x=0
    · simp [hz]
    · have hc := h k i j l x (p.inside k hk x hz) hi hj hl
      rw [←smul_sub,←smul_add]
      congr 1
      change n i j l x-n k j l x+n k i l x-n k i j x=0 at hc
      calc
        _ = n i j l x-(n i j l x-n k j l x+n k i l x-n k i j x) := by abel
        _ = _ := by rw [hc,sub_zero]
  rw [hSum,←Finset.sum_smul,p.sum_one,one_smul]

/-- Two actual lifts of the very same 2-cochain differ by a
weighted coboundary on all true double intersections. -/
theorem book_cech_weighted_difference_of_lifts (p : BookFiniteCechWeights U)
    (a b : ι→ι→B→A) (n : ι→ι→ι→B→A)
    (ha : ∀ i j k x,x∈U i → x∈U j → x∈U k → bookCechDeltaOne a i j k x=n i j k x)
    (hb : ∀ i j k x,x∈U i → x∈U j → x∈U k → bookCechDeltaOne b i j k x=n i j k x)
    (i j : ι) (x : B) (hi : x∈U i) (hj : x∈U j) :
    bookCechDeltaZero (bookCechWeightOne p (fun i j x => a i j x-b i j x)) i j x=a i j x-b i j x := by
  apply book_cech_delta_weight_one_of_cocycle p _ _ i j x hi hj
  intro i j k x hi hj hk
  change (a j k x-b j k x)-(a i k x-b i k x)+(a i j x-b i j x)=0
  calc
    _ = bookCechDeltaOne a i j k x-bookCechDeltaOne b i j k x := by
      unfold bookCechDeltaOne
      abel
    _ = 0 := by rw [ha i j k x hi hj hk,hb i j k x hi hj hk,sub_self]

#print axioms book_cech_delta_weight_one_of_cocycle
#print axioms book_cech_delta_weight_two_of_cocycle
#print axioms book_cech_weighted_difference_of_lifts
end CannasHarness.Smooth.Ch30NativeChern
