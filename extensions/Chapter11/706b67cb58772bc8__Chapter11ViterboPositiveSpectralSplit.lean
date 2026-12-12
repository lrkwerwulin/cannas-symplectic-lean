import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! The genuine positive-eigenvalue cutoff of a compact symmetric operator.
The set of eigenvalues above the cutoff is finite by compactness and 
orthogonality of actual normalized eigenvectors. No finite-rank
approximant or external spectral finiteness premise is needed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 70000000
set_option synthInstance.maxHeartbeats 300000

noncomputable section
open Set Function Filter Topology Module End
open scoped RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboPositiveSpectralSplit

variable {X : Type*} [NormedAddCommGroup X]

section Definitions
variable [NormedSpace ℝ X]

def ViterboPositiveEigenvalue (K : X→L[ℝ]X) (ε : ℝ) :=
  {a : ℝ // ε<a ∧ HasEigenvalue K.toLinearMap a}

def viterboPositiveSpectralSpace (K : X→L[ℝ]X) (ε : ℝ) : Submodule ℝ X :=
  ⨆ a : ViterboPositiveEigenvalue K ε, eigenspace K.toLinearMap a.val

end Definitions

variable [InnerProductSpace ℝ X]

theorem viterbo_eigenvalue_unit_vector (K : X→L[ℝ]X) {a : ℝ}
    (ha : HasEigenvalue K.toLinearMap a) :
    ∃ v : X,v ∈ eigenspace K.toLinearMap a ∧ ‖v‖=1 := by
  obtain ⟨w,hw,h0⟩ := ha.exists_hasEigenvector
  refine ⟨‖w‖⁻¹•w,(eigenspace K.toLinearMap a).smul_mem _ hw,?_⟩
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]

theorem viterbo_positive_eigenvalues_finite (K : X→L[ℝ]X)
    (hK : IsCompactOperator K) (hS : K.IsSymmetric) {ε : ℝ} (he : 0<ε) :
    Finite (ViterboPositiveEigenvalue K ε) := by
  classical
  choose v hv using (fun a : ViterboPositiveEigenvalue K ε =>
    viterbo_eigenvalue_unit_vector K a.property.2)
  have hval (a : ViterboPositiveEigenvalue K ε) : K (v a)=a.val•v a :=
    (mem_eigenspace_iff.mp (hv a).1)
  have hlarge (a : ViterboPositiveEigenvalue K ε) : ε<‖K (v a)‖ := by
    have ha : 0<a.val := he.trans a.property.1
    rw [hval,norm_smul,Real.norm_of_nonneg ha.le,(hv a).2,mul_one]
    exact a.property.1
  have hsep (a b : ViterboPositiveEigenvalue K ε) (hab : a≠b) :
      ε<dist (K (v a)) (K (v b)) := by
    have hne : a.val≠b.val := fun h=>hab (Subtype.ext h)
    have hOrth : ⟪v a,v b⟫=0 :=
      hS.orthogonalFamily_eigenspaces hne ⟨v a,(hv a).1⟩ ⟨v b,(hv b).1⟩
    rw [dist_eq_norm]
    apply (hlarge a).trans_le
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hOp : ⟪K (v a),-(K (v b))⟫=0 := by
      rw [hval a,hval b,inner_neg_right,real_inner_smul_left,real_inner_smul_right,hOrth]
      ring
    have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hOp
    simp only [←pow_two,norm_neg,←sub_eq_add_neg] at hp
    rw [hp]
    linarith only [sq_nonneg ‖K (v b)‖]
  obtain ⟨A,hA,hIm⟩ := hK.image_closedBall_subset_compact 1
  obtain ⟨centers,hfin,hcover⟩ := Metric.totallyBounded_iff.mp hA.totallyBounded (ε/2) (half_pos he)
  have hex (a : ViterboPositiveEigenvalue K ε) :
      ∃ c : centers,dist (K (v a)) c<ε/2 := by
    have hi : K (v a) ∈ K '' Metric.closedBall 0 1 := by
      refine ⟨v a,?_,rfl⟩
      rw [Metric.mem_closedBall,dist_zero_right,(hv a).2]
    obtain ⟨c,hc⟩ := mem_iUnion.mp (hcover (hIm hi))
    obtain ⟨hmem,hball⟩ := mem_iUnion.mp hc
    exact ⟨⟨c,hmem⟩,Metric.mem_ball.mp hball⟩
  choose c hc using hex
  letI : Finite centers := hfin
  refine Finite.of_injective c ?_
  intro a b hab
  by_contra hn
  have ht := dist_triangle (K (v a)) (c a : X) (K (v b))
  rw [hab,dist_comm (c b : X) (K (v b))] at ht
  have ha := hc a
  rw [hab] at ha
  linarith only [hsep a b hn,ht,ha,hc b]

variable [CompleteSpace X]

theorem viterbo_positive_spectral_space_finite_dimensional (K : X→L[ℝ]X)
    (hK : IsCompactOperator K) (hS : K.IsSymmetric) {ε : ℝ} (he : 0<ε) :
    FiniteDimensional ℝ (viterboPositiveSpectralSpace K ε) := by
  letI := viterbo_positive_eigenvalues_finite K hK hS he
  letI (a : ViterboPositiveEigenvalue K ε) :
      FiniteDimensional ℝ (eigenspace K.toLinearMap a.val) :=
    ContinuousLinearMap.finite_dimensional_eigenspace hK a.val (he.trans a.property.1).ne'
  unfold viterboPositiveSpectralSpace
  infer_instance

omit [CompleteSpace X] in
theorem viterbo_positive_spectral_space_le_of_commute (K : X→L[ℝ]X)
    (ε : ℝ) (A : X→ₗ[ℝ]X) (hA : ∀ x,A (K x)=K (A x))
    {x : X} (hx : x ∈ viterboPositiveSpectralSpace K ε) :
    A x ∈ viterboPositiveSpectralSpace K ε := by
  refine Submodule.iSup_induction (fun a : ViterboPositiveEigenvalue K ε =>
    eigenspace K.toLinearMap a.val) (motive:=fun x=>A x∈viterboPositiveSpectralSpace K ε)
    hx ?_ ?_ ?_
  · intro a w hw
    apply le_iSup (fun a : ViterboPositiveEigenvalue K ε=>eigenspace K.toLinearMap a.val) a
    rw [mem_eigenspace_iff] at hw ⊢
    change K (A w)=a.val•A w
    rw [←hA w,show K w=a.val•w from hw,map_smul]
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy

omit [CompleteSpace X] in
theorem viterbo_positive_spectral_complement_invariant (K : X→L[ℝ]X) (hS : K.IsSymmetric)
    (ε : ℝ) {x : X} (hx : x ∈ (viterboPositiveSpectralSpace K ε)ᗮ) :
    K x ∈ (viterboPositiveSpectralSpace K ε)ᗮ := by
  refine (Submodule.mem_orthogonal _ _).mpr fun w hw=>?_
  rw [←hS.apply_clm w x]
  exact Submodule.inner_right_of_mem_orthogonal
    (viterbo_positive_spectral_space_le_of_commute K ε K.toLinearMap (fun _=>rfl) hw) hx

#print axioms viterbo_positive_eigenvalues_finite
#print axioms viterbo_positive_spectral_space_finite_dimensional
#print axioms viterbo_positive_spectral_space_le_of_commute
#print axioms viterbo_positive_spectral_complement_invariant
end CannasHarness.Smooth.Ch11ViterboPositiveSpectralSplit
