import CannasHarness.Chapter11ViterboPositiveSpectralComplementBound

/-! The high-positive spectrum is genuinely separated from the
linking frequency. Orthogonality of distinct eigenspaces supplies
a lower quadratic bound with the actual ambient Hilbert pairing. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 350000
noncomputable section
open Set Function Filter Module End
open scoped RealInnerProductSpace BigOperators

namespace CannasHarness.Smooth.Ch11ViterboActualSpectralLinkSplit
open Ch11ViterboPositiveSpectralSplit Ch11ViterboPositiveSpectralComplementBound
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

theorem viterbo_compact_symmetric_chooses_link_spectral_gap
    (K : X→L[ℝ]X) (hc : IsCompactOperator K) (hS : K.IsSymmetric)
    {ε ell b : ℝ} (he : 0<ε) (h₁ : ε<ell) (h₂ : ell<b) :
    ∃ d : ℝ, ell≤d ∧ d<b ∧ ∀ z : ℝ,d<z→HasEigenvalue K.toLinearMap z→b≤z := by
  classical
  letI : Finite (ViterboPositiveEigenvalue K ε) := viterbo_positive_eigenvalues_finite K hc hS he
  letI : Fintype (ViterboPositiveEigenvalue K ε) := Fintype.ofFinite _
  let S : Finset ℝ := insert ell ((Finset.univ.image (fun x : ViterboPositiveEigenvalue K ε=>x.val)).filter (fun x=>x<b))
  have hEll : ell∈S := Finset.mem_insert_self _ _
  let d := S.max' ⟨ell,hEll⟩
  have hD : d∈S := Finset.max'_mem _ _
  have hSmall : ∀ x∈S,x<b := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hz
    · exact h₂
    · exact (Finset.mem_filter.mp hz).2
  refine ⟨d,S.le_max' ell hEll,hSmall d hD,?_⟩
  intro z hz hEig
  by_contra! hn
  have hZ : ε<z := h₁.trans ((S.le_max' ell hEll).trans_lt hz)
  have hzS : z∈S :=
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨⟨z,hZ,hEig⟩,Finset.mem_univ _,rfl⟩,hn⟩)
  exact (not_lt_of_ge (S.le_max' z hzS)) hz

theorem viterbo_spectral_span_antitone_threshold (K : X→L[ℝ]X) {q d : ℝ}
    (h : q≤d) :
    viterboPositiveSpectralSpace K d≤viterboPositiveSpectralSpace K q := by
  refine iSup_le fun a=>?_
  exact le_iSup (fun z : ViterboPositiveEigenvalue K q=>eigenspace K.toLinearMap z.val)
    ⟨a.val,h.trans_lt a.property.1,a.property.2⟩

theorem viterbo_small_eigenvector_orthogonal_to_large_spectral_span
    (K : X→L[ℝ]X) (hS : K.IsSymmetric) {a d : ℝ}
    (had : a≤d) {v : X} (hv : K v=a•v) :
    v∈(viterboPositiveSpectralSpace K d)ᗮ := by
  apply (Submodule.mem_orthogonal _ _).mpr
  intro x hx
  refine Submodule.iSup_induction (fun b : ViterboPositiveEigenvalue K d=>eigenspace K.toLinearMap b.val)
    (motive:=fun x=>⟪x,v⟫=0) hx ?_ ?_ ?_
  · intro b y hy
    have hne : b.val≠a := (had.trans_lt b.property.1).ne'
    exact hS.orthogonalFamily_eigenspaces hne ⟨y,hy⟩ ⟨v,mem_eigenspace_iff.mpr hv⟩
  · exact inner_zero_left v
  · intro x y hx hy
    simp only [inner_add_left,hx,hy,add_zero]

theorem viterbo_large_spectral_span_quadratic_lower
    (K : X→L[ℝ]X) (hS : K.IsSymmetric) {d b : ℝ}
    (hb : ∀ z : ℝ,d<z→HasEigenvalue K.toLinearMap z→b≤z)
    {x : X} (hx : x∈viterboPositiveSpectralSpace K d) :
    b*‖x‖^2≤⟪K x,x⟫ := by
  classical
  let P := fun a : ViterboPositiveEigenvalue K d=>eigenspace K.toLinearMap a.val
  obtain ⟨f,hf,rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp P x).mp hx
  let t := f.support
  have hOrth (i j : ViterboPositiveEigenvalue K d) (hij : i≠j) :
      ⟪f i,f j⟫=0 :=
    hS.orthogonalFamily_eigenspaces (fun h=>hij (Subtype.ext h)) ⟨f i,hf i⟩ ⟨f j,hf j⟩
  have hDiag (i : ViterboPositiveEigenvalue K d) (hi : i∈t) :
      ⟪f i,∑ j ∈ t,f j⟫=‖f i‖^2 := by
    rw [inner_sum,←real_inner_self_eq_norm_sq]
    exact Finset.sum_eq_single_of_mem i hi (fun j _ hj=>hOrth i j hj.symm)
  change b*‖∑j ∈ t,f j‖^2≤⟪K (∑j ∈ t,f j),∑j ∈ t,f j⟫
  have hNorm : ‖∑j ∈ t,f j‖^2=∑i ∈ t,‖f i‖^2 := by
    rw [←real_inner_self_eq_norm_sq,sum_inner]
    exact Finset.sum_congr rfl hDiag
  have hQuad : ⟪K (∑j ∈ t,f j),∑j ∈ t,f j⟫=∑i ∈ t,i.val*‖f i‖^2 := by
    rw [map_sum,sum_inner]
    apply Finset.sum_congr rfl
    intro i hi
    have hKi : K (f i)=i.val•f i := mem_eigenspace_iff.mp (hf i)
    rw [hKi,real_inner_smul_left,hDiag i hi]
  rw [hNorm,Finset.mul_sum,hQuad]
  exact Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_right
    (hb i.val i.property.1 i.property.2) (sq_nonneg _)

#print axioms viterbo_compact_symmetric_chooses_link_spectral_gap
#print axioms viterbo_small_eigenvector_orthogonal_to_large_spectral_span
#print axioms viterbo_large_spectral_span_quadratic_lower
end CannasHarness.Smooth.Ch11ViterboActualSpectralLinkSplit

