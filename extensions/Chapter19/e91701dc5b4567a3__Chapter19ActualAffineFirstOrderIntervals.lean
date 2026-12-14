import CannasHarness.Chapter19ActualVelocityAffineEulerLagrange
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

/-! Actual one-sided derivatives at the physical endpoints, native local
first-order existence, and uniqueness across every common finite
trajectory interval without any global Lipschitz assumption. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Function Metric
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch19ActualAffine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure FieldPath (U : Set E) (X : E → E) (a b : ℝ) (γ : ℝ → E) : Prop where
  inChart : MapsTo γ (Icc a b) U
  smooth : ContDiffOn ℝ ∞ γ (Icc a b)
  derivative : ∀ t ∈ Icc a b, HasDerivWithinAt γ (X (γ t)) (Icc a b) t

structure BookPath (U : Set E) (P : E → ℝ) (A : E → Dual E) (a b : ℝ) (γ : ℝ → E) : Prop where
  inChart : MapsTo γ (Icc a b) U
  smooth : ContDiffOn ℝ ∞ γ (Icc a b)
  euler : ∀ t ∈ Ioo a b,
    let v := fun s => derivWithin γ (Icc a b) s
    HasDerivWithinAt (fun s => bookMomentum P A (γ s) (v s))
      (bookPosition P A (γ t) (v t)) (Icc a b) t

theorem FieldPath.restrict {X : E → E} {U : Set E} {a b c d : ℝ} {γ : ℝ → E}
    (h : FieldPath U X a b γ) (hsub : Icc c d ⊆ Icc a b) : FieldPath U X c d γ :=
  ⟨h.inChart.mono_left hsub,h.smooth.mono hsub,fun t ht => (h.derivative t (hsub ht)).mono hsub⟩

theorem bookPath_iff_fieldPath [FiniteDimensional ℝ E]
    {P : E → ℝ} {A : E → Dual E} {U : Set E}
    (hU : IsOpen U) (hP : ContDiffOn ℝ ∞ P U) (hA : ContDiffOn ℝ ∞ A U)
    (hK : Nonsingular U A) {a b : ℝ} (hab : a < b) {γ : ℝ → E} :
    BookPath U P A a b γ ↔ FieldPath U (bookField P A) a b γ := by
  let v := fun s => derivWithin γ (Icc a b) s
  have huniq := uniqueDiffOn_Icc hab
  have hdiff (h : ContDiffOn ℝ ∞ γ (Icc a b)) (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt γ (v t) (Icc a b) t :=
    ((h t ht).differentiableWithinAt (by simp)).hasDerivWithinAt
  have he (h : ContDiffOn ℝ ∞ γ (Icc a b)) (hm : MapsTo γ (Icc a b) U)
      (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun s => bookMomentum P A (γ s) (v s))
        (bookPosition P A (γ t) (v t)) (Icc a b) t ↔ v t = bookField P A (γ t) :=
    book_eulerLagrangeWithin_iff_field ht (huniq t ht)
      (((hP _ (hm ht)).contDiffAt (hU.mem_nhds (hm ht))).differentiableAt (by simp))
      (((hA _ (hm ht)).contDiffAt (hU.mem_nhds (hm ht))).differentiableAt (by simp))
      (hK _ (hm ht)) (hdiff h t ht)
  constructor
  · intro h
    have hi : EqOn v (fun t => bookField P A (γ t)) (Ioo a b) :=
      fun t ht => (he h.smooth h.inChart t (Ioo_subset_Icc_self ht)).mp (h.euler t ht)
    have hcv := h.smooth.continuousOn_derivWithin huniq (by simp)
    have hcX := (bookField_contDiffOn hU hP hA hK).continuousOn.comp h.smooth.continuousOn h.inChart
    have hfull := hi.of_subset_closure hcv hcX Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne])
    exact ⟨h.inChart,h.smooth,fun t ht => (hdiff h.smooth t ht).congr_deriv (hfull ht)⟩
  · intro h
    refine ⟨h.inChart,h.smooth,?_⟩
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    exact (he h.smooth h.inChart t ht').mpr ((h.derivative t ht').derivWithin (huniq t ht'))

private theorem FieldPath.compactLipschitz {U : Set E} {X : E → E} (hU : IsOpen U)
    (hX : ContDiffOn ℝ ∞ X U) {a b : ℝ} {γ η : ℝ → E}
    (hγ : FieldPath U X a b γ) (hη : FieldPath U X a b η) :
    ∃ K, LipschitzOnWith K X (γ '' Icc a b ∪ η '' Icc a b) := by
  let L := γ '' Icc a b ∪ η '' Icc a b
  have hL : IsCompact L :=
    (isCompact_Icc.image_of_continuousOn hγ.smooth.continuousOn).union
    (isCompact_Icc.image_of_continuousOn hη.smooth.continuousOn)
  have hsub : L ⊆ U := union_subset (mapsTo_iff_image_subset.mp hγ.inChart)
    (mapsTo_iff_image_subset.mp hη.inChart)
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hL
  intro x hx
  have hC : ContDiffAt ℝ 1 X x :=
    ((hX x (hsub hx)).contDiffAt (hU.mem_nhds (hsub hx))).of_le (by simp)
  obtain ⟨K, T, hT, hL⟩ := hC.exists_lipschitzOnWith
  exact ⟨K,T,mem_nhdsWithin_of_mem_nhds hT,hL⟩

/-- Applies on the whole time interval in the original chart, even if
the actual field is not globally Lipschitz. -/
theorem FieldPath.eqOn_initial {U : Set E} {X : E → E} (hU : IsOpen U)
    (hX : ContDiffOn ℝ ∞ X U) {a b : ℝ} {γ η : ℝ → E}
    (hγ : FieldPath U X a b γ) (hη : FieldPath U X a b η)
    (hp : γ a = η a) : EqOn γ η (Icc a b) := by
  obtain ⟨K,hL⟩ := hγ.compactLipschitz hU hX hη
  exact ODE_solution_unique_of_mem_Icc_right (v := fun (_ : ℝ) => X)
    (s := fun _ => γ '' Icc a b ∪ η '' Icc a b) (fun _ _ => hL)
    hγ.smooth.continuousOn
    (fun t ht => (hγ.derivative t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => Or.inl (mem_image_of_mem γ (Ico_subset_Icc_self ht)))
    hη.smooth.continuousOn
    (fun t ht => (hη.derivative t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => Or.inr (mem_image_of_mem η (Ico_subset_Icc_self ht)))
    hp

theorem FieldPath.eqOn_center {U : Set E} {X : E → E} (hU : IsOpen U)
    (hX : ContDiffOn ℝ ∞ X U) {a b t₀ : ℝ} {γ η : ℝ → E}
    (hγ : FieldPath U X a b γ) (hη : FieldPath U X a b η)
    (ht₀ : t₀ ∈ Ioo a b) (hp : γ t₀ = η t₀) : EqOn γ η (Icc a b) := by
  obtain ⟨K,hL⟩ := hγ.compactLipschitz hU hX hη
  exact ODE_solution_unique_of_mem_Icc (v := fun (_ : ℝ) => X)
    (s := fun _ => γ '' Icc a b ∪ η '' Icc a b) (fun _ _ => hL) ht₀
    hγ.smooth.continuousOn (fun t ht => (hγ.derivative t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (fun t ht => Or.inl (mem_image_of_mem γ (Ioo_subset_Icc_self ht)))
    hη.smooth.continuousOn (fun t ht => (hη.derivative t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (fun t ht => Or.inr (mem_image_of_mem η (Ioo_subset_Icc_self ht))) hp

theorem exists_centered_fieldPath [CompleteSpace E] {U : Set E} {X : E → E}
    (hU : IsOpen U) (hX : ContDiffOn ℝ ∞ X U) (a : ℝ) {p : E} (hp : p ∈ U) :
    ∃ r > (0 : ℝ), ∃ γ : ℝ → E, γ a = p ∧ FieldPath U X (a-r) (a+r) γ := by
  have hC : ContDiffAt ℝ 1 X p := ((hX p hp).contDiffAt (hU.mem_nhds hp)).of_le (by simp)
  obtain ⟨γ,h₀,δ,hδ,hd⟩ :=
    ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ hC a
  have hev : ∀ᶠ t in 𝓝 a, HasDerivAt γ (X (γ t)) t :=
    Filter.Eventually.mono (Ioo_mem_nhds (by linarith) (by linarith)) hd
  have hct := hev.self_of_nhds.continuousAt
  obtain ⟨ε,hε,hgood⟩ := Metric.eventually_nhds_iff_ball.mp
    (hev.and (hct.preimage_mem_nhds (by rw [h₀]; exact hU.mem_nhds hp)))
  let r : ℝ := ε / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hb (t : ℝ) (ht : t ∈ Icc (a-r) (a+r)) : t ∈ ball a ε := by
    rw [Real.ball_eq_Ioo]
    have hl : a - r ≤ t := ht.1
    have hu : t ≤ a + r := ht.2
    dsimp only [r] at hl hu
    exact ⟨by linarith,by linarith⟩
  have hm : MapsTo γ (Icc (a-r) (a+r)) U := fun t ht => (hgood t (hb t ht)).2
  have hd' (t : ℝ) (ht : t ∈ Icc (a-r) (a+r)) :
      HasDerivWithinAt γ (X (γ t)) (Icc (a-r) (a+r)) t :=
    (hgood t (hb t ht)).1.hasDerivWithinAt
  have hXu : ContDiffOn ℝ ∞ (Function.uncurry (fun (_ : ℝ) => X)) (Icc (a-r) (a+r) ×ˢ U) :=
    hX.comp contDiffOn_snd (fun _ h => h.2)
  have hs := ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (n := ⊤) hXu hd' hm
  exact ⟨r,hr,γ,h₀,hm,hs,hd'⟩

/-- The first-order affine-velocity case really has a locally unique
smooth solution from an initial position alone. -/
theorem original_affine_local_book_path [FiniteDimensional ℝ E]
    {P : E → ℝ} {A : E → Dual E} {U : Set E}
    (hU : IsOpen U) (hP : ContDiffOn ℝ ∞ P U) (hA : ContDiffOn ℝ ∞ A U)
    (hK : Nonsingular U A) (a : ℝ) {p : E} (hp : p ∈ U) :
    ∃ r > (0 : ℝ), ∃ γ : ℝ → E, γ a = p ∧ BookPath U P A (a-r) (a+r) γ ∧
      ∀ (s : ℝ), 0 < s → ∀ η : ℝ → E, η a = p → BookPath U P A (a-s) (a+s) η →
        η =ᶠ[𝓝 a] γ := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hX := bookField_contDiffOn hU hP hA hK
  obtain ⟨r,hr,γ,hγ₀,hγ⟩ := exists_centered_fieldPath hU hX a hp
  refine ⟨r,hr,γ,hγ₀,(bookPath_iff_fieldPath hU hP hA hK (by linarith)).mpr hγ,?_⟩
  intro s hs η hη₀ hη
  let m := min r s
  have hm : 0 < m := lt_min hr hs
  have hmr : Icc (a-m) (a+m) ⊆ Icc (a-r) (a+r) :=
    Icc_subset_Icc (sub_le_sub_left (min_le_left r s) a) (add_le_add_right (min_le_left r s) a)
  have hms : Icc (a-m) (a+m) ⊆ Icc (a-s) (a+s) :=
    Icc_subset_Icc (sub_le_sub_left (min_le_right r s) a) (add_le_add_right (min_le_right r s) a)
  have hη' := (bookPath_iff_fieldPath hU hP hA hK (by linarith)).mp hη
  have he := (hη'.restrict hms).eqOn_center hU hX (hγ.restrict hmr)
    (show a ∈ Ioo (a-m) (a+m) from ⟨by linarith,by linarith⟩) (hη₀.trans hγ₀.symm)
  exact he.eventuallyEq_of_mem (Icc_mem_nhds (by linarith) (by linarith))

#print axioms bookPath_iff_fieldPath
#print axioms FieldPath.eqOn_initial
#print axioms original_affine_local_book_path

end CannasHarness.Smooth.Ch19ActualAffine
