import CannasHarness.Chapter18ActualJointLevelCommutingFlows

/-! A fixed-time map of the actual original Hamiltonian clock is
symplectic and transports the other original Hamiltonian fields at
every point where that time really belongs to the maximal domain.
Use a compact segment inside the genuine finite-time domain, not
completeness on a whole fiber, at its starting point, or anywhere. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
noncomputable section
open Set Filter Function Topology ChartedSpace Manifold Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18JointRegular
open Ch06ActualTimeFlow Ch18ActualFlowPreservation Ch03DeRhamOne

private theorem open_ordered_time_segment_has_closed_extension {D : Set ℝ}
    (hO : IsOpen D) (hC : OrdConnected D) {t : ℝ} (h0 : (0:ℝ)∈D) (ht : t∈D) :
    ∃ a b : ℝ, (0:ℝ)∈Ioo a b ∧ t∈Ioo a b ∧ Icc a b⊆D := by
  let m := min (0:ℝ) t
  let M := max (0:ℝ) t
  have hle : m≤M := (min_le_left _ _).trans (le_max_left _ _)
  have hU := hC.uIcc_subset h0 ht
  have hm : m∈D := hU (show m∈Icc m M from ⟨le_rfl,hle⟩)
  have hM : M∈D := hU (show M∈Icc m M from ⟨hle,le_rfl⟩)
  obtain ⟨l,u,⟨hl,hu⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hO.mem_nhds hm)
  obtain ⟨l',u',⟨hl',hu'⟩,hs'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hO.mem_nhds hM)
  let a := (l+m)/2
  let b := (M+u')/2
  have ha : a<m := by dsimp [a]; linarith
  have hb : M<b := by dsimp [b]; linarith
  have haD : a∈D := hs ⟨by dsimp [a]; linarith,ha.trans hu⟩
  have hbD : b∈D := hs' ⟨hl'.trans hb,by dsimp [b]; linarith⟩
  exact ⟨a,b,⟨ha.trans_le (min_le_left _ _),(le_max_left _ _).trans_lt hb⟩,
    ⟨ha.trans_le (min_le_right _ _),(le_max_right _ _).trans_lt hb⟩,hC.out haD hbD⟩

variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)

/-- Fixed time is an actual partial diffeomorphism at its exact
ambient maximal initial-time domain, with no completeness premise. -/
theorem clock_isLocalDiffeomorphAt_admissible (i : Fin n) {t : ℝ} {p : M} (ht : t∈H.domain i p) :
    IsLocalDiffeomorphAt IM IM ∞ (H.clock i t) p := by
  let φ := actualMaximalTimeFlowPartialDiffeomorph (H.stationary_smooth i) t 0
  exact φ.isLocalDiffeomorphAt IM IM ∞ (show p∈φ.source from ht)

/-- Every actual admissible finite time admits a simultaneous open
time-and-initial-point rectangle connecting it to time zero. -/
theorem clock_admissible_local_rectangle (i : Fin n) {t : ℝ} {p : M} (ht : t∈H.domain i p) :
    ∃ a b : ℝ, ∃ V : Set M, IsOpen V ∧ p∈V ∧ (0:ℝ)∈Ioo a b ∧ t∈Ioo a b ∧
      Ioo a b ×ˢ V ⊆ H.domainSet i := by
  let D := H.domain i p
  have h0 : (0:ℝ)∈D := (actualMaximalTimeDomain_initial (H.stationary_smooth i) 0 p).1
  have hOD : IsOpen D := actualMaximalTimeDomain_open _ _ _
  have hCD : OrdConnected D := actualMaximalTimeDomain_ordConnected _ _ _
  obtain ⟨a,b,h0I,htI,hK⟩ := open_ordered_time_segment_has_closed_extension hOD hCD h0 ht
  let K := Icc a b
  have hpK : K ×ˢ ({p} : Set M) ⊆ H.domainSet i := by
    rintro ⟨r,q⟩ ⟨hr,hq⟩
    have hqp : q=p := mem_singleton_iff.mp hq
    subst q
    exact hK hr
  obtain ⟨U,V,_,hV,hKU,hpV,hUV⟩ :=
    generalized_tube_lemma (isCompact_Icc : IsCompact K) isCompact_singleton
      (H.clock_open_smooth i).1 hpK
  exact ⟨a,b,V,hV,hpV (mem_singleton _),h0I,htI,
    fun z hz => hUV ⟨hKU (Ioo_subset_Icc_self hz.1),hz.2⟩⟩

/-- Ambient symplecticity at every admissible time, not only on
a compact or complete original joint level. -/
theorem clock_preserves_at_admissible_time (i : Fin n) {t : ℝ} {p : M} (ht : t∈H.domain i p) :
    Form.pullback (H.clock i t) H.form.form p = H.form.form p := by
  obtain ⟨a,b,V,hV,hp,h0,htI,hRect⟩ := H.clock_admissible_local_rectangle i ht
  let T := Ioo a b
  let Φ : ℝ×M→M := fun z => H.clock i z.1 z.2
  have hΦ : ActualOriginalLocalFlowOn (H.field i).atPoint Φ T V :=
    ⟨isOpen_Ioo,hV,h0,(H.clock_open_smooth i).2.mono hRect,fun x _ => H.clock_zero i x,
      fun s hs x hx => H.clock_ode i x (hRect (show (s,x)∈T ×ˢ V from ⟨hs,hx⟩))⟩
  have hH := native_scalar_potential_zero_form_isSmooth (H.f i) (H.hamiltonian i).1
  have hSm := Ch16LocalExteriorCalculus.exteriorDerivative_isSmooth _ hH
  have hCl := Ch16LocalExteriorCalculus.exteriorDerivative_isClosed _ hH
  exact actual_closed_contraction_preserves_original_local_flow H.form hΦ isPreconnected_Ioo
    (H.contraction_exact i ▸ hSm) (H.contraction_exact i ▸ hCl) t htI p hp

theorem clock_pushes_other_field_at_admissible_time (i j : Fin n) {t : ℝ} {p : M}
    (ht : t∈H.domain i p) :
    mfderiv IM IM (H.clock i t) p ((H.field j).atPoint p) =
      (H.field j).atPoint (H.clock i t p) := by
  let φ := H.clock i t
  let L := mfderiv IM IM φ p
  let y := φ p
  have hφ := H.clock_isLocalDiffeomorphAt_admissible i ht
  have hS : Surjective L := (hφ.mfderivToContinuousLinearEquiv (by simp)).surjective
  have he : H.f j ∘ φ =ᶠ[𝓝 p] H.f j := by
    have hO : IsOpen {x : M | t∈H.domain i x} :=
      (H.clock_open_smooth i).1.preimage (continuous_const.prodMk continuous_id)
    filter_upwards [hO.mem_nhds ht] with q hq
    exact H.clock_integral i j q hq
  have hD := mfderiv_comp p ((H.hamiltonian j).1.mdifferentiableAt (by simp))
    (hφ.mdifferentiableAt (by simp))
  rw [he.mfderiv_eq] at hD
  change L ((H.field j).atPoint p) = (H.field j).atPoint y
  rw [H.field_original j y]
  apply actualJointHamiltonianVector_unique H.form (H.f j) y
  intro v
  obtain ⟨u,rfl⟩ := hS v
  have hP := H.clock_preserves_at_admissible_time i ht
  have hω : Form.eval₂ H.form.form y (L ((H.field j).atPoint p)) (L u) =
      Form.eval₂ H.form.form p ((H.field j).atPoint p) u := by
    have hEval := DFunLike.congr_fun hP (![ (H.field j).atPoint p,u ] : Fin 2→E)
    change H.form.form y (L ∘ (![ (H.field j).atPoint p,u ] : Fin 2→E)) =
      Form.eval₂ H.form.form p ((H.field j).atPoint p) u at hEval
    rw [←hEval]
    apply congrArg (H.form.form y)
    funext k
    fin_cases k <;> rfl
  exact hω.trans (((H.hamiltonian j).2 p u).trans (DFunLike.congr_fun hD u))

end ActualJointHamiltonianData

#print axioms ActualJointHamiltonianData.clock_admissible_local_rectangle
#print axioms ActualJointHamiltonianData.clock_isLocalDiffeomorphAt_admissible
#print axioms ActualJointHamiltonianData.clock_preserves_at_admissible_time
#print axioms ActualJointHamiltonianData.clock_pushes_other_field_at_admissible_time
end CannasHarness.Smooth.Ch18JointRegular
