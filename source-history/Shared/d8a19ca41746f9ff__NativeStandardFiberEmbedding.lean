import CannasHarness.NativeSingularActionAngle

noncomputable section
open Filter Set
open scoped Classical ContDiff Topology

namespace CannasHarness.NativeDelzant

abbrev ActualFaceFiberPatch {n : ℕ} (z : Fin n → ℂ) (c : Fin (VisibleCount z) → ℝ) :
    Set (Fin n → ℂ) :=
  (singularActionAngleChart z c).target ∩ {v | standardMoment v = standardMoment z}

def faceFiberModel {n : ℕ} (z : Fin n → ℂ) (θ : Fin (VisibleCount z) → ℝ) :
    RealAngleLift (VisibleCount z) × (ZeroCoordinate z → ℂ) :=
  ((standardMoment (faceReadout z z).1, θ), 0)

def faceFiberParam {n : ℕ} (z : Fin n → ℂ) (c : Fin (VisibleCount z) → ℝ)
    (θ : Fin (VisibleCount z) → ℝ) : Fin n → ℂ :=
  singularActionAngleChart z c (faceFiberModel z θ)

def faceFiberAngles {n : ℕ} (z v : Fin n → ℂ) (c : Fin (VisibleCount z) → ℝ) :
    Fin (VisibleCount z) → ℝ :=
  ((singularActionAngleChart z c).symm v).1.2

theorem singularChart_fiber_iff {n : ℕ} (z v : Fin n → ℂ) (c : Fin (VisibleCount z) → ℝ)
    (hv : v ∈ (singularActionAngleChart z c).target) :
    standardMoment v = standardMoment z ↔
      (singularActionAngleChart z c).symm v = faceFiberModel z (faceFiberAngles z v c) := by
  obtain ⟨h₁,h₂⟩ := singularActionAngleChart_moment z v c hv
  constructor
  · intro he
    apply Prod.ext
    · apply Prod.ext
      · funext i
        exact (h₁ i).symm.trans (congrFun he (visibleEnumeration z i).val)
      · rfl
    · funext i
      have hz := congrFun he i.val
      rw [h₂ i] at hz
      have h0 : standardMoment z i.val = 0 := by simp [standardMoment, i.property]
      rw [h0] at hz
      exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left Real.pi_ne_zero)
  · intro he
    funext i
    by_cases hi : z i = 0
    · let j : ZeroCoordinate z := ⟨i,hi⟩
      rw [h₂ j, he]
      simp [faceFiberModel, standardMoment, hi]
    · let j := (visibleEnumeration z).symm ⟨i,hi⟩
      have hj : (visibleEnumeration z j).val = i :=
        congrArg Subtype.val ((visibleEnumeration z).apply_symm_apply ⟨i,hi⟩)
      calc
        standardMoment v i = ((singularActionAngleChart z c).symm v).1.1 j :=
          hj ▸ h₁ j
        _ = standardMoment z i := by
          rw [he]
          change standardMoment z (visibleEnumeration z j).val = standardMoment z i
          rw [hj]

theorem faceFiberModel_mem_source {n : ℕ} (z : Fin n → ℂ) (c θ : Fin (VisibleCount z) → ℝ) :
    faceFiberModel z θ ∈ (singularActionAngleChart z c).source ↔ θ ∈ (angleWindow c).source := by
  change ((∀ i, 0 < standardMoment (faceReadout z z).1 i) ∧ θ ∈ (angleWindow c).source) ∧
    (0 : ZeroCoordinate z → ℂ) ∈ univ ↔ _
  have h (i : Fin (VisibleCount z)) : 0 < standardMoment (faceReadout z z).1 i := by
    change 0 < Real.pi * Complex.normSq (z (visibleEnumeration z i).val)
    exact mul_pos Real.pi_pos
      (lt_of_le_of_ne (Complex.normSq_nonneg _) (fun e =>
        (visibleEnumeration z i).property (Complex.normSq_eq_zero.mp e.symm)))
  simp [h]

theorem faceFiberParam_mem {n : ℕ} (z : Fin n → ℂ) (c θ : Fin (VisibleCount z) → ℝ)
    (hθ : θ ∈ (angleWindow c).source) : faceFiberParam z c θ ∈ ActualFaceFiberPatch z c := by
  let e := singularActionAngleChart z c
  have hs := (faceFiberModel_mem_source z c θ).2 hθ
  have ht := e.map_source hs
  refine ⟨ht, (singularChart_fiber_iff z (faceFiberParam z c θ) c ht).2 ?_⟩
  have h := e.left_inv hs
  change e.symm (faceFiberParam z c θ) = faceFiberModel z θ at h
  have hangle : faceFiberAngles z (faceFiberParam z c θ) c = θ :=
    congrArg (fun p => p.1.2) h
  rw [hangle]
  exact h

theorem faceFiberAngles_mem {n : ℕ} (z v : Fin n → ℂ) (c : Fin (VisibleCount z) → ℝ)
    (hv : v ∈ ActualFaceFiberPatch z c) : faceFiberAngles z v c ∈ (angleWindow c).source := by
  have h := (singularActionAngleChart z c).map_target hv.1
  rw [(singularChart_fiber_iff z v c hv.1).1 hv.2] at h
  exact (faceFiberModel_mem_source z c _).1 h

theorem faceFiberParam_smooth {n : ℕ} (z : Fin n → ℂ) (c : Fin (VisibleCount z) → ℝ) :
    ContDiffOn ℝ ∞ (faceFiberParam z c) (angleWindow c).source := by
  have hm : ContDiff ℝ ∞ (faceFiberModel z) :=
    (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
  exact (singularActionAngleChart_smooth z c).1.comp hm.contDiffOn
    (fun θ hθ => (faceFiberModel_mem_source z c θ).2 hθ)

theorem faceFiberAngles_smooth {n : ℕ} (z : Fin n → ℂ) (c : Fin (VisibleCount z) → ℝ) :
    ContDiffOn ℝ ∞ (fun v => faceFiberAngles z v c) (singularActionAngleChart z c).target :=
  (contDiff_snd.comp contDiff_fst).comp_contDiffOn (singularActionAngleChart_smooth z c).2

/-- A chart on the actual ambient fiber intersection, including singular
moment values, has exactly the remaining real angle variables. -/
def actualFaceFiberHomeomorph {n : ℕ} (z : Fin n → ℂ) (c : Fin (VisibleCount z) → ℝ) :
    (angleWindow c).source ≃ₜ ActualFaceFiberPatch z c where
  toFun θ := ⟨faceFiberParam z c θ,faceFiberParam_mem z c θ θ.property⟩
  invFun v := ⟨faceFiberAngles z v c,faceFiberAngles_mem z v c v.property⟩
  left_inv θ := by
    apply Subtype.ext
    exact congrArg (fun p => p.1.2) ((singularActionAngleChart z c).left_inv
      ((faceFiberModel_mem_source z c θ).2 θ.property))
  right_inv v := by
    apply Subtype.ext
    have he := (singularChart_fiber_iff z v c v.property.1).1 v.property.2
    change singularActionAngleChart z c (faceFiberModel z (faceFiberAngles z v c)) = v.val
    rw [← he]
    exact (singularActionAngleChart z c).right_inv v.property.1
  continuous_toFun := ((faceFiberParam_smooth z c).continuousOn.restrict).subtype_mk _
  continuous_invFun := ((faceFiberAngles_smooth z c).continuousOn.mono inter_subset_left).restrict.subtype_mk _

/-- Its differential has the actual angle readout derivative as left
inverse. This certifies immersion of the parametrization, not just a
topological description of the fiber. -/
theorem faceFiberParam_differential_leftInverse {n : ℕ} (z : Fin n → ℂ)
    (c θ : Fin (VisibleCount z) → ℝ) (hθ : θ ∈ (angleWindow c).source) :
    Function.LeftInverse
      (fderiv ℝ (fun v => faceFiberAngles z v c) (faceFiberParam z c θ))
      (fderiv ℝ (faceFiberParam z c) θ) := by
  have hp : DifferentiableAt ℝ (faceFiberParam z c) θ :=
    (((faceFiberParam_smooth z c) θ hθ).contDiffAt ((angleWindow c).open_source.mem_nhds hθ)).differentiableAt (by simp)
  have hm := (faceFiberParam_mem z c θ hθ).1
  have ha : DifferentiableAt ℝ (fun v => faceFiberAngles z v c) (faceFiberParam z c θ) :=
    (((faceFiberAngles_smooth z c) _ hm).contDiffAt
      ((singularActionAngleChart z c).open_target.mem_nhds hm)).differentiableAt (by simp)
  have he : (fun v => faceFiberAngles z v c) ∘ faceFiberParam z c =ᶠ[𝓝 θ] id := by
    filter_upwards [(angleWindow c).open_source.mem_nhds hθ] with a ha'
    exact congrArg Subtype.val ((actualFaceFiberHomeomorph z c).left_inv ⟨a,ha'⟩)
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp θ ha hp, fderiv_id] at hd
  intro v
  exact congrArg (fun L : (Fin (VisibleCount z) → ℝ) →L[ℝ] (Fin (VisibleCount z) → ℝ) => L v) hd

/-- Every tangent of the actual fiber is the derivative of the angle
parametrization, and every such derivative is a true curve velocity. -/
theorem faceFiberParam_velocity_iff {n : ℕ} (z : Fin n → ℂ)
    (c θ : Fin (VisibleCount z) → ℝ) (hθ : θ ∈ (angleWindow c).source) (v : Fin n → ℂ) :
    actualMomentFiberVelocity (faceFiberParam z c θ) v ↔
      ∃ w, fderiv ℝ (faceFiberParam z c) θ w = v := by
  let p := faceFiberParam z c θ
  let B := faceFiberParam z c
  let A := fun v : Fin n → ℂ => faceFiberAngles z v c
  have hp := faceFiberParam_mem z c θ hθ
  have hA : DifferentiableAt ℝ A p :=
    (((faceFiberAngles_smooth z c) _ hp.1).contDiffAt
      ((singularActionAngleChart z c).open_target.mem_nhds hp.1)).differentiableAt (by simp)
  have hB : DifferentiableAt ℝ B θ :=
    (((faceFiberParam_smooth z c) θ hθ).contDiffAt
      ((angleWindow c).open_source.mem_nhds hθ)).differentiableAt (by simp)
  have hAp : A p = θ :=
    congrArg Subtype.val ((actualFaceFiberHomeomorph z c).left_inv ⟨θ,hθ⟩)
  constructor
  · rintro ⟨γ,hγ,hD,hM⟩
    have hdA := hA.hasFDerivAt.comp_hasDerivAt_of_eq 0 hD hγ.symm
    have harg : (A ∘ γ) 0 = θ := by exact (congrArg A hγ).trans hAp
    have hdB := hB.hasFDerivAt.comp_hasDerivAt_of_eq 0 hdA harg.symm
    have htarget : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ (singularActionAngleChart z c).target :=
      hD.continuousAt ((singularActionAngleChart z c).open_target.mem_nhds (hγ.symm ▸ hp.1))
    have he : γ =ᶠ[𝓝 (0 : ℝ)] B ∘ A ∘ γ := by
      filter_upwards [htarget,hM] with t ht hm
      exact (congrArg Subtype.val ((actualFaceFiberHomeomorph z c).right_inv
        ⟨γ t, ht, hm.trans hp.2⟩)).symm
    exact ⟨_,(hdB.congr_of_eventuallyEq he).unique hD⟩
  · rintro ⟨w, rfl⟩
    let γ : ℝ → Fin (VisibleCount z) → ℝ := fun t => θ + t • w
    have hγ : γ 0 = θ := by simp [γ]
    have hd : HasDerivAt γ w 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add θ
    refine ⟨B ∘ γ, congrArg B hγ, hB.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd hγ.symm, ?_⟩
    have he : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ (angleWindow c).source :=
      hd.continuousAt ((angleWindow c).open_source.mem_nhds (hγ.symm ▸ hθ))
    filter_upwards [he] with t ht
    exact (faceFiberParam_mem z c (γ t) ht).2.trans hp.2.symm

end CannasHarness.NativeDelzant
