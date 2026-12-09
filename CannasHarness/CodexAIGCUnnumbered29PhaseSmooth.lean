import CannasHarness.CodexAIGCUnnumbered29PhaseSlice
import CannasHarness.CodexAIGCUnnumbered29VertexRadius

/-! Explicit monomial normalization by the actual kernel torus. -/
set_option autoImplicit false
noncomputable section
open Set
open scoped BigOperators ContDiff
namespace CannasHarness.Delzant
variable {n d : ℕ}

private def ch29InverseColumns (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) :
    Fin n → Fin n → ℤ :=
  fun j ↦ b.equivFun (Pi.basisFun ℤ (Fin n) j)

/-- Inverse of the basis torus homomorphism given by the inverse integer columns. -/
theorem ch29BasisTorus_monomialRightInverse (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (u : Fin n → Circle) :
    torusProjection b (torusProjection (ch29InverseColumns b) u) = u := by
  let s := b.equivFun.toLinearMap
  have hZ : (ch28LatticeProjection b).comp s = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change (∑ i, b.equivFun x i • b i) = x
    exact b.sum_repr x
  have hR := ch28RealProjection_comp_section b s hZ
  have hcols : ch28RealProjection (ch29InverseColumns b) = ch28RealSection s := by
    apply (Pi.basisFun ℝ (Fin n)).ext
    intro j
    rw [ch28ColumnMap_basisFun, ch28RealSection, Module.Basis.constr_basis]
    rfl
  obtain ⟨x,rfl⟩ := ch28TorusLift_surjective u
  rw [ch28TorusProjection_lift, ch28TorusProjection_lift, hcols]
  exact congrArg ch28TorusLift (LinearMap.congr_fun hR x)

private def ch29SupportedExtend (face : Fin n ↪ Fin d) (u : Fin n → Circle) :
    Fin d → Circle := by
  classical
  exact fun j ↦ if h : j ∈ range face then u h.choose else 1

private theorem ch29SupportedExtend_off (face : Fin n ↪ Fin d) (u : Fin n → Circle)
    (j : Fin d) (hj : j ∉ range face) : ch29SupportedExtend face u j = 1 := by
  unfold ch29SupportedExtend
  rw [dif_neg hj]

private theorem ch29SupportedExtend_on (face : Fin n ↪ Fin d) (u : Fin n → Circle)
    (i : Fin n) : ch29SupportedExtend face u (face i) = u i := by
  classical
  have hi : face i ∈ range face := ⟨i,rfl⟩
  unfold ch29SupportedExtend
  rw [dif_pos hi, face.injective hi.choose_spec]

/-- Correct a prescribed torus vector into the kernel by multiplying a
supported inverse monomial of its projected torus value. -/
def ch29KernelMonomialLift (v : Fin d → Fin n → ℤ) (face : Fin n ↪ Fin d)
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (u : Fin d → Circle) : Fin d → Circle :=
  ch29SupportedExtend face (torusProjection (ch29InverseColumns b) (torusProjection v u)⁻¹) * u

theorem ch29KernelMonomialLift_spec (v : Fin d → Fin n → ℤ) (face : Fin n ↪ Fin d)
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (hb : ∀ i, v (face i) = b i)
    (u : Fin d → Circle) :
    torusProjection v (ch29KernelMonomialLift v face b u) = 1 ∧
    ∀ j ∉ range face, ch29KernelMonomialLift v face b u j = u j := by
  let t := torusProjection (ch29InverseColumns b) (torusProjection v u)⁻¹
  have hE : torusProjection v (ch29SupportedExtend face t) = (torusProjection v u)⁻¹ := by
    rw [ch29TorusProjection_restrict_supported v face b hb _ (ch29SupportedExtend_off face t)]
    have h : ch29SupportedExtend face t ∘ face = t := funext (ch29SupportedExtend_on face t)
    rw [h]
    exact ch29BasisTorus_monomialRightInverse b _
  constructor
  · change torusProjection v (ch29SupportedExtend face t * u) = 1
    have hm (a c : Fin d → Circle) : torusProjection v (a*c) =
        torusProjection v a * torusProjection v c := by
      funext j
      simp only [torusProjection, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]
    rw [hm, hE, inv_mul_cancel]
  · intro j hj
    change ch29SupportedExtend face t j * u j = u j
    rw [ch29SupportedExtend_off face t j hj, one_mul]

/-- The genuine open ambient patch where all omitted coordinates are nonzero. -/
def ch29OmittedNonzero (face : Fin n ↪ Fin d) : Set (Fin d → ℂ) :=
  {z | ∀ j ∉ range face, z j ≠ 0}

theorem ch29OmittedNonzero_isOpen (face : Fin n ↪ Fin d) : IsOpen (ch29OmittedNonzero face) := by
  classical
  rw [show ch29OmittedNonzero face = ⋂ j : Fin d, {z : Fin d → ℂ | j ∉ range face → z j ≠ 0} by
    ext z; simp [ch29OmittedNonzero]]
  apply isOpen_iInter_of_finite
  intro j
  by_cases hj : j ∈ range face
  · simp [hj]
  · simp only [hj, not_false_eq_true, true_implies]
    exact isOpen_ne_fun (continuous_apply j) continuous_const

private def ch29PhaseRatio (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨(‖z‖ : ℂ) / z, by
    change (‖z‖ : ℂ) / z ∈ Metric.sphere 0 1
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)]⟩

/-- Use the complex ratio |z|/z where an omitted phase is needed. -/
def ch29InputPhase (face : Fin n ↪ Fin d) (z : Fin d → ℂ) (j : Fin d) : Circle := by
  classical
  exact if h : j ∉ range face ∧ z j ≠ 0 then ch29PhaseRatio (z j) h.2 else 1

private theorem ch29InputPhase_coe (face : Fin n ↪ Fin d) (z : Fin d → ℂ) (j : Fin d)
    (h : j ∉ range face ∧ z j ≠ 0) :
    (ch29InputPhase face z j : ℂ) = (‖z j‖ : ℂ) / z j := by
  classical
  unfold ch29InputPhase
  rw [dif_pos h]
  rfl

private theorem ch29InputPhase_smooth (face : Fin n ↪ Fin d) (j : Fin d) :
    ContDiffOn ℝ ∞ (fun z : Fin d → ℂ ↦ (ch29InputPhase face z j : ℂ)) (ch29OmittedNonzero face) := by
  classical
  by_cases hj : j ∈ range face
  · apply contDiffOn_const.congr
    intro z _
    have hnot : ¬ (j ∉ range face ∧ z j ≠ 0) := fun h ↦ h.1 hj
    unfold ch29InputPhase
    rw [dif_neg hnot]
  · let Z := (ContinuousLinearMap.proj (R := ℝ) j : (Fin d → ℂ) →L[ℝ] ℂ)
    have hr := Complex.reCLM.contDiff.comp Z.contDiff (n := ∞)
    have hi := Complex.imCLM.contDiff.comp Z.contDiff (n := ∞)
    have hs : ContDiff ℝ ∞ (fun z : Fin d → ℂ ↦ Complex.normSq (z j)) := by
      simp only [Complex.normSq_apply]
      exact (hr.mul hr).add (hi.mul hi)
    have hnorm : ContDiffOn ℝ ∞ (fun z : Fin d → ℂ ↦ (‖z j‖ : ℂ)) (ch29OmittedNonzero face) := by
      have hh : ContDiffOn ℝ ∞ (fun z : Fin d → ℂ ↦ Real.sqrt (Complex.normSq (z j))) (ch29OmittedNonzero face) :=
        hs.contDiffOn.sqrt (fun z hz ↦ by
          rw [Complex.normSq_eq_norm_sq]
          exact pow_ne_zero _ (norm_ne_zero_iff.mpr (hz j hj)))
      have h := Complex.ofRealCLM.contDiff.comp_contDiffOn hh
      simpa only [Function.comp_def, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _), Complex.ofRealCLM_apply] using h
    have hdiv : ContDiffOn ℝ ∞ (fun z : Fin d → ℂ ↦ (‖z j‖ : ℂ) / z j)
        (ch29OmittedNonzero face) :=
      by
        have hinv : ContDiffOn ℝ ∞ (fun z : Fin d → ℂ ↦ (z j)⁻¹) (ch29OmittedNonzero face) := by
          exact (show ContDiffOn ℝ ∞ (fun z : Fin d → ℂ ↦ z j) (ch29OmittedNonzero face) from
            Z.contDiff.contDiffOn).inv (fun z hz ↦ hz j hj)
        simp only [div_eq_mul_inv]
        exact hnorm.mul hinv
    apply hdiv.congr
    intro z hz
    exact ch29InputPhase_coe face z j ⟨hj, hz j hj⟩

private theorem ch29Complex_zpow_smoothOn {s : Set (Fin d → ℂ)}
    {f : (Fin d → ℂ) → ℂ} (hf : ContDiffOn ℝ ∞ f s)
    (hn : ∀ x ∈ s, f x ≠ 0) (k : ℤ) :
    ContDiffOn ℝ ∞ (fun x ↦ f x ^ k) s := by
  cases k with
  | ofNat m => exact hf.pow m
  | negSucc m =>
    simp only [zpow_negSucc]
    exact (hf.pow (m+1)).inv (fun x hx ↦ pow_ne_zero _ (hn x hx))

private theorem ch29TorusProjection_coe_smooth {m l : ℕ} (v : Fin m → Fin l → ℤ)
    (u : (Fin d → ℂ) → Fin m → Circle) (s : Set (Fin d → ℂ))
    (hu : ∀ i, ContDiffOn ℝ ∞ (fun z ↦ (u z i : ℂ)) s) (j : Fin l) :
    ContDiffOn ℝ ∞ (fun z ↦ (torusProjection v (u z) j : ℂ)) s := by
  have h : (fun z ↦ (torusProjection v (u z) j : ℂ)) =
      fun z ↦ ∏ i, (u z i : ℂ) ^ v i j := by
    funext z
    change Circle.coeHom (∏ i, u z i ^ v i j) = _
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ Circle.coe_zpow (u z i) (v i j)
  rw [h]
  exact contDiffOn_prod (fun i _ ↦ ch29Complex_zpow_smoothOn (hu i)
    (fun z _ ↦ by
      intro he
      have hn := Circle.norm_coe (u z i)
      rw [he, norm_zero] at hn
      norm_num at hn) _)

/-- The explicit kernel gauge of a point, a finite monomial expression in
the phases of its nonzero omitted coordinates. -/
def ch29ExplicitGauge (v : Fin d → Fin n → ℤ) (face : Fin n ↪ Fin d)
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (z : Fin d → ℂ) : Fin d → Circle :=
  ch29KernelMonomialLift v face b (ch29InputPhase face z)

theorem ch29ExplicitGauge_smooth (v : Fin d → Fin n → ℤ) (face : Fin n ↪ Fin d)
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) :
    ContDiffOn ℝ ∞ (fun z : Fin d → ℂ ↦ fun i : Fin d ↦ (ch29ExplicitGauge v face b z i : ℂ))
      (ch29OmittedNonzero face) := by
  classical
  let u := ch29InputPhase face
  let t (z : Fin d → ℂ) := torusProjection (ch29InverseColumns b) (torusProjection v (u z))⁻¹
  have ht (i : Fin n) :
      ContDiffOn ℝ ∞ (fun z ↦ (t z i : ℂ)) (ch29OmittedNonzero face) := by
    apply ch29TorusProjection_coe_smooth
    intro i
    have h := ch29TorusProjection_coe_smooth v u (ch29OmittedNonzero face)
      (ch29InputPhase_smooth face) i
    simp only [Pi.inv_apply, Circle.coe_inv]
    exact h.inv (fun z _ ↦ by
      intro he
      have hn := Circle.norm_coe (torusProjection v (u z) i)
      rw [he, norm_zero] at hn
      norm_num at hn)
  apply contDiffOn_pi.mpr
  intro j
  have hExt : ContDiffOn ℝ ∞ (fun z ↦ (ch29SupportedExtend face (t z) j : ℂ))
      (ch29OmittedNonzero face) := by
    by_cases hj : j ∈ range face
    · obtain ⟨i,rfl⟩ := hj
      simp only [ch29SupportedExtend_on]
      exact ht i
    · simp only [ch29SupportedExtend_off face _ j hj]
      exact contDiffOn_const
  simpa only [ch29ExplicitGauge, ch29KernelMonomialLift, Pi.mul_apply, Circle.coe_mul, t, u] using
    hExt.mul (ch29InputPhase_smooth face j)

theorem ch29ExplicitGauge_normalizes (v : Fin d → Fin n → ℤ) (face : Fin n ↪ Fin d)
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (hb : ∀ i, v (face i) = b i)
    (z : Fin d → ℂ) (hz : z ∈ ch29OmittedNonzero face) :
    torusProjection v (ch29ExplicitGauge v face b z) = 1 ∧
      ∀ j ∉ range face, diagonalAction (ch29ExplicitGauge v face b z) z j = (‖z j‖ : ℂ) := by
  obtain ⟨hk,hc⟩ := ch29KernelMonomialLift_spec v face b hb (ch29InputPhase face z)
  refine ⟨hk, fun j hj ↦ ?_⟩
  change (ch29KernelMonomialLift v face b (ch29InputPhase face z) j : ℂ) * z j = _
  rw [hc j hj, ch29InputPhase_coe face z j ⟨hj, hz j hj⟩]
  exact div_mul_cancel₀ _ (hz j hj)

/-- The actual phase-normalized ambient point varies smoothly on the nonzero patch. -/
theorem ch29ExplicitNormalization_smooth (v : Fin d → Fin n → ℤ)
    (face : Fin n ↪ Fin d) (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) :
    ContDiffOn ℝ ∞ (fun z ↦ diagonalAction (ch29ExplicitGauge v face b z) z) (ch29OmittedNonzero face) := by
  apply contDiffOn_pi.mpr
  intro j
  have h := (contDiffOn_pi.mp (ch29ExplicitGauge_smooth v face b) j)
  exact h.mul (ContinuousLinearMap.proj (R := ℝ) j : (Fin d → ℂ) →L[ℝ] ℂ).contDiff.contDiffOn

end CannasHarness.Delzant
#print axioms CannasHarness.Delzant.ch29BasisTorus_monomialRightInverse
#print axioms CannasHarness.Delzant.ch29KernelMonomialLift_spec

#print axioms CannasHarness.Delzant.ch29ExplicitGauge_normalizes
#print axioms CannasHarness.Delzant.ch29ExplicitNormalization_smooth
