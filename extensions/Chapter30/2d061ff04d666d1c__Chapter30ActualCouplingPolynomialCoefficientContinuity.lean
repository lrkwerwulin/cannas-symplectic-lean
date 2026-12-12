import CannasHarness.Chapter30ActualPositiveVectorPencilPolynomial

/-! Finite-variable coefficient continuity needed to integrate the
actual chart Liouville polynomial. The basis/reference coefficient
may vary in the chart; its sign is locally constant where nonzero. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000
noncomputable section
open Set Filter Topology
open scoped BigOperators
namespace CannasHarness.Smooth.Ch30BookCircle

variable {I X : Type*} [DecidableEq I] [TopologicalSpace X]
local notation "P" => MvPolynomial I ℝ

def NativeVectorCoeffContinuousOn (p : X→P) (U : Set X) : Prop :=
  ∀ m : I→₀ℕ,ContinuousOn (fun x => (p x).coeff m) U

omit [DecidableEq I] in
private theorem vector_coeff_const (p : P) (U : Set X) :
    NativeVectorCoeffContinuousOn (fun _ : X => p) U :=
  fun _ => continuousOn_const

private theorem vector_coeff_C {f : X→ℝ} {U : Set X} (hf : ContinuousOn f U) :
    NativeVectorCoeffContinuousOn (fun x => MvPolynomial.C (σ:=I) (f x)) U := by
  intro m
  by_cases h : 0=m
  · simpa only [MvPolynomial.coeff_C,if_pos h] using hf
  · simp only [MvPolynomial.coeff_C,if_neg h]
    exact continuousOn_const

omit [DecidableEq I] in
private theorem vector_coeff_add {p q : X→P} {U : Set X}
    (hp : NativeVectorCoeffContinuousOn p U) (hq : NativeVectorCoeffContinuousOn q U) :
    NativeVectorCoeffContinuousOn (fun x => p x+q x) U := by
  intro m
  have h : ContinuousOn (fun x => (p x).coeff m+(q x).coeff m) U := (hp m).add (hq m)
  simpa only [MvPolynomial.coeff_add] using h

omit [DecidableEq I] in
private theorem vector_coeff_sub {p q : X→P} {U : Set X}
    (hp : NativeVectorCoeffContinuousOn p U) (hq : NativeVectorCoeffContinuousOn q U) :
    NativeVectorCoeffContinuousOn (fun x => p x-q x) U := by
  intro m
  have h : ContinuousOn (fun x => (p x).coeff m-(q x).coeff m) U := (hp m).sub (hq m)
  simpa only [MvPolynomial.coeff_sub] using h

private theorem vector_coeff_mul {p q : X→P} {U : Set X}
    (hp : NativeVectorCoeffContinuousOn p U) (hq : NativeVectorCoeffContinuousOn q U) :
    NativeVectorCoeffContinuousOn (fun x => p x*q x) U := by
  intro m
  simp only [MvPolynomial.coeff_mul]
  exact continuousOn_finsetSum _ (fun d _ => (hp d.1).mul (hq d.2))

omit [DecidableEq I] in
private theorem vector_coeff_sum {ι : Type*} {U : Set X}
    (s : Finset ι) (f : ι→X→P)
    (h : ∀ i∈s,NativeVectorCoeffContinuousOn (f i) U) :
    NativeVectorCoeffContinuousOn (fun x => ∑ i∈s,f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using vector_coeff_const (0:P) U
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact vector_coeff_add (h i (Finset.mem_insert_self i s))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem vector_coeff_prod {ι : Type*} {U : Set X}
    (s : Finset ι) (f : ι→X→P)
    (h : ∀ i∈s,NativeVectorCoeffContinuousOn (f i) U) :
    NativeVectorCoeffContinuousOn (fun x => ∏ i∈s,f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using vector_coeff_const (1:P) U
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact vector_coeff_mul (h i (Finset.mem_insert_self i s))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

variable {V : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V] {n : ℕ}

theorem book_native_vector_signed_coefficient_continuousOn
    (B : X→LinearMap.BilinForm ℝ V) (C : X→I→LinearMap.BilinForm ℝ V)
    (b : X→PairIndex n→V) (U : Set X)
    (hB : ∀ p q,ContinuousOn (fun x => B x (b x p) (b x q)) U)
    (hC : ∀ i p q,ContinuousOn (fun x => C x i (b x p) (b x q)) U) :
    NativeVectorCoeffContinuousOn (fun x => bookNormalizedPairedVectorPolynomial (B x) (C x) (b x)) U := by
  unfold bookNormalizedPairedVectorPolynomial bookPairedVectorAffinePolynomial
  apply vector_coeff_mul (vector_coeff_const _ U)
  apply vector_coeff_sum
  intro σ _
  apply vector_coeff_mul (vector_coeff_const _ U)
  apply vector_coeff_prod
  intro i _
  unfold bookVectorAffineBilinEntry
  apply vector_coeff_sub (vector_coeff_C (hB _ _))
  apply vector_coeff_sum
  intro j _
  exact vector_coeff_mul (vector_coeff_C (hC j _ _)) (vector_coeff_const _ U)

/-- Local sign selection preserves continuous coefficients on the
native nondegenerate chart; no globally preassigned orientation. -/
theorem book_native_vector_positive_coefficient_continuousOn
    (B : X→LinearMap.BilinForm ℝ V) (C : X→I→LinearMap.BilinForm ℝ V)
    (b : X→PairIndex n→V) (U : Set X)
    (hB : ∀ p q,ContinuousOn (fun x => B x (b x p) (b x q)) U)
    (hC : ∀ i p q,ContinuousOn (fun x => C x i (b x p) (b x q)) U)
    (hNZ : ∀ x∈U,MvPolynomial.eval 0 (bookNormalizedPairedVectorPolynomial (B x) (C x) (b x))≠0) :
    NativeVectorCoeffContinuousOn (fun x => bookPositivePairedVectorPolynomial (B x) (C x) (b x)) U := by
  let q : X→P := fun x => bookNormalizedPairedVectorPolynomial (B x) (C x) (b x)
  let g : X→ℝ := fun x => MvPolynomial.eval 0 (q x)
  have hq := book_native_vector_signed_coefficient_continuousOn B C b U hB hC
  have hg : ContinuousOn g U := by
    change ContinuousOn (fun x => MvPolynomial.eval 0 (q x)) U
    simp only [MvPolynomial.eval_zero,MvPolynomial.constantCoeff_eq]
    exact hq 0
  intro m x hx
  have hs : g x≠0 := hNZ x hx
  by_cases h : 0<g x
  · refine (hq m x hx).congr_of_eventuallyEq_of_mem ?_ hx
    filter_upwards [(hg x hx).eventually (Ioi_mem_nhds h)] with y hy
    change (if 0≤g y then q y else -q y).coeff m=(q y).coeff m
    rw [if_pos (le_of_lt hy)]
  · have hn : g x<0 := (lt_or_gt_of_ne hs).resolve_right h
    refine ((hq m x hx).neg).congr_of_eventuallyEq_of_mem ?_ hx
    filter_upwards [(hg x hx).eventually (Iio_mem_nhds hn)] with y hy
    change (if 0≤g y then q y else -q y).coeff m=-(q y).coeff m
    rw [if_neg (not_le_of_gt hy),MvPolynomial.coeff_neg]

#print axioms book_native_vector_signed_coefficient_continuousOn
#print axioms book_native_vector_positive_coefficient_continuousOn
end CannasHarness.Smooth.Ch30BookCircle
