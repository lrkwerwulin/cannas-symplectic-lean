import CannasHarness.Chapter30ActualPairedMultivariatePolynomial
import Mathlib.Topology.Order.IntermediateValue

/-! A genuine positive native determinant density on any retained
connected finite-dimensional affine-coupling window, with one
orientation sign fixed at zero for the entire window. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6700000
noncomputable section
open Set Module
open scoped BigOperators
namespace CannasHarness.Smooth.Ch30BookCircle

theorem book_multivariate_real_polynomial_continuous {I : Type*} (Q : MvPolynomial I ℝ) :
    Continuous (fun x : I→ℝ => MvPolynomial.eval x Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using (continuous_const : Continuous (fun _ : I→ℝ => a))
  | add q r hq hr =>
      have h : Continuous (fun x : I→ℝ => MvPolynomial.eval x q + MvPolynomial.eval x r) := hq.add hr
      simpa only [map_add] using h
  | mul_X q i hq =>
      have h : Continuous (fun x : I→ℝ => MvPolynomial.eval x q * x i) := hq.mul (continuous_apply i)
      simpa only [map_mul,MvPolynomial.eval_X] using h

variable {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V] {n : ℕ}

theorem book_vector_affine_bilin_skew
    (B : LinearMap.BilinForm ℝ V) (C : I→LinearMap.BilinForm ℝ V)
    (hB : ∀ u v,B u v= -B v u) (hC : ∀ i u v,C i u v= -C i v u)
    (x : I→ℝ) (u v : V) : bookVectorAffineBilin B C x u v= -bookVectorAffineBilin B C x v u := by
  simp only [bookVectorAffineBilin,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  have he : (∑ i, x i*C i u v)=-(∑ i, x i*C i v u) := by
    rw [←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => by rw [hC i u v,mul_neg])
  rw [hB u v,he]
  ring

def bookPositivePairedVectorPolynomial (B : LinearMap.BilinForm ℝ V)
    (C : I→LinearMap.BilinForm ℝ V) (b : PairIndex n→V) : MvPolynomial I ℝ :=
  let q := bookNormalizedPairedVectorPolynomial B C b
  if 0≤MvPolynomial.eval 0 q then q else -q

theorem book_positive_paired_vector_degree
    (B : LinearMap.BilinForm ℝ V) (C : I→LinearMap.BilinForm ℝ V) (b : PairIndex n→V) :
    (bookPositivePairedVectorPolynomial B C b).totalDegree≤n := by
  dsimp only [bookPositivePairedVectorPolynomial]
  split <;> simpa using book_normalized_paired_vector_degree B C b

theorem book_nondegenerate_vector_affine_pencil_density_polynomial [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) (C : I→LinearMap.BilinForm ℝ V)
    (b : Basis (PairIndex n) ℝ V)
    (hB : ∀ u v,B u v= -B v u) (hC : ∀ i u v,C i u v= -C i v u)
    (U : Set (I→ℝ)) (hU : IsPreconnected U) (h0 : 0∈U)
    (hND : ∀ x∈U,∀ u, (∀ v,bookVectorAffineBilin B C x u v=0)→u=0) :
    ∀ x∈U,Real.sqrt (LinearMap.BilinForm.toMatrix b (bookVectorAffineBilin B C x)).det=
      MvPolynomial.eval x (bookPositivePairedVectorPolynomial B C b) := by
  let q := bookNormalizedPairedVectorPolynomial B C b
  let e : (I→ℝ)→ℝ := fun x => MvPolynomial.eval x q
  have hDQ (x : I→ℝ) (hx : x∈U) :
      Real.sqrt (LinearMap.BilinForm.toMatrix b (bookVectorAffineBilin B C x)).det=|e x| ∧ e x≠0 := by
    change _=|MvPolynomial.eval x (bookNormalizedPairedVectorPolynomial B C b)| ∧
      MvPolynomial.eval x (bookNormalizedPairedVectorPolynomial B C b)≠0
    rw [book_normalized_paired_vector_eval]
    exact book_normalized_paired_volume_sqrt_det (bookVectorAffineBilin B C x) b
      (book_vector_affine_bilin_skew B C hB hC x) (hND x hx)
  have hNZ : (0:ℝ)∉e '' U := by
    rintro ⟨x,hx,he⟩
    exact (hDQ x hx).2 he
  have he : Continuous e := book_multivariate_real_polynomial_continuous q
  have hIm : OrdConnected (e '' U) := (hU.image e he.continuousOn).ordConnected
  intro x hx
  rw [(hDQ x hx).1]
  change |e x|=MvPolynomial.eval x (if 0≤e 0 then q else -q)
  have hm0 : e 0∈e '' U := mem_image_of_mem _ h0
  have hmx : e x∈e '' U := mem_image_of_mem _ hx
  by_cases h₀ : 0≤e 0
  · rw [if_pos h₀,abs_of_nonneg]
    by_contra! hn
    exact hNZ (hIm.out hmx hm0 ⟨hn.le,h₀⟩)
  · rw [if_neg h₀,map_neg,abs_of_nonpos]
    by_contra! hn
    exact hNZ (hIm.out hm0 hmx ⟨(lt_of_not_ge h₀).le,hn.le⟩)

#print axioms book_multivariate_real_polynomial_continuous
#print axioms book_positive_paired_vector_degree
#print axioms book_nondegenerate_vector_affine_pencil_density_polynomial
end CannasHarness.Smooth.Ch30BookCircle
