import CannasHarness.Chapter19ActualPotentialMorseGdelta

/-! Real linear perturbation as a continuous family of actual smooth
potentials. The last theorem explicitly takes the small-tilt statement
as an input; it is not a proof of Sard or a strong Whitney topology claim. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000
noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace CannasHarness.Smooth.Ch19PotentialJets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def tilted (F : E → ℝ) (ℓ : Covector E) (x : E) : ℝ := F x - ℓ x

private theorem tilted_smooth {U : Set E} {F : E → ℝ} (hF : ContDiffOn ℝ ∞ F U)
    (ℓ : Covector E) : ContDiffOn ℝ ∞ (tilted F ℓ) U :=
  hF.sub ℓ.contDiff.contDiffOn

private theorem tilted_first {U : Set E} (hU : IsOpen U)
    {F : E → ℝ} (hF : ContDiffOn ℝ ∞ F U) {x : E} (hx : x ∈ U) (ℓ : Covector E) :
    fderiv ℝ (tilted F ℓ) x = fderiv ℝ F x - ℓ := by
  have hl : (1 : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl 1
  have hD : DifferentiableAt ℝ F x :=
    (((hF.of_le hl) x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  exact (hD.hasFDerivAt.sub ℓ.hasFDerivAt).fderiv

private theorem tilted_second {U : Set E} (hU : IsOpen U)
    {F : E → ℝ} (hF : ContDiffOn ℝ ∞ F U) {x : E} (hx : x ∈ U) (ℓ : Covector E) :
    fderiv ℝ (fderiv ℝ (tilted F ℓ)) x = fderiv ℝ (fderiv ℝ F) x := by
  have he : fderiv ℝ (tilted F ℓ) =ᶠ[𝓝 x] (fun y => fderiv ℝ F y - ℓ) :=
    Filter.Eventually.mono (hU.mem_nhds hx) (fun _ hy => tilted_first hU hF hy ℓ)
  rw [he.fderiv_eq, fderiv_sub_const]

def actualTilt {U : Set E} (hU : IsOpen U) (F : E → ℝ)
    (hF : ContDiffOn ℝ ∞ F U) (ℓ : Covector E) : Potential hU :=
  actualPotential hU (tilted F ℓ) (tilted_smooth hF ℓ)

theorem actualTilt_zero {U : Set E} (hU : IsOpen U) (F : E → ℝ)
    (hF : ContDiffOn ℝ ∞ F U) :
    actualTilt hU F hF 0 = actualPotential hU F hF := by
  apply (actualPotential_eq_iff_eqOn hU _ _).mpr
  intro x _
  simp [tilted]

theorem actualTilt_morse_iff {U : Set E} (hU : IsOpen U) (F : E → ℝ)
    (hF : ContDiffOn ℝ ∞ F U) (ℓ : Covector E) :
    Morse (actualTilt hU F hF ℓ) ↔
      ∀ x ∈ U, fderiv ℝ (fun y => F y - ℓ y) x = 0 →
        Function.Bijective (fderiv ℝ (fderiv ℝ (fun y => F y - ℓ y)) x) :=
  actualPotential_morse_iff hU _ _

/-- Continuity of values, first differential and Hessian on every compact
subset, for the true smooth perturbations of any specified (F). -/
theorem continuous_actualTilt {U : Set E} (hU : IsOpen U) (F : E → ℝ)
    (hF : ContDiffOn ℝ ∞ F U) : Continuous (actualTilt hU F hF) := by
  let τ : Covector E → JetData U := fun ℓ => (actualTilt hU F hF ℓ).1
  let p := actualPotential hU F hF
  have hv : Continuous (fun ℓ : Covector E => (τ ℓ).1) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun q : Covector E × U => F q.2.1 - q.1 q.2.1)
    exact (p.1.1.continuous.comp continuous_snd).sub
      (continuous_fst.clm_apply (continuous_subtype_val.comp continuous_snd))
  have hD : Continuous (fun ℓ : Covector E => (τ ℓ).2.1) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun q : Covector E × U => fderiv ℝ (tilted F q.1) q.2.1)
    have he : (fun q : Covector E × U => fderiv ℝ (tilted F q.1) q.2.1) =
        (fun q : Covector E × U => fderiv ℝ F q.2.1 - q.1) :=
      funext (fun q => tilted_first hU hF q.2.2 q.1)
    rw [he]
    exact (p.1.2.1.continuous.comp continuous_snd).sub continuous_fst
  have hH : Continuous (fun ℓ : Covector E => (τ ℓ).2.2) := by
    have he : (fun ℓ : Covector E => (τ ℓ).2.2) = fun _ => p.1.2.2 :=
      funext (fun ℓ => ContinuousMap.ext (fun x => tilted_second hU hF x.2 ℓ))
    rw [he]
    exact continuous_const
  exact (hv.prodMk (hD.prodMk hH)).subtype_mk _

theorem tendsto_actualTilt_zero {U : Set E} (hU : IsOpen U) (F : E → ℝ)
    (hF : ContDiffOn ℝ ∞ F U) :
    Tendsto (actualTilt hU F hF) (𝓝 0) (𝓝 (actualPotential hU F hF)) := by
  simpa only [actualTilt_zero] using (continuous_actualTilt hU F hF).tendsto (0 : Covector E)

/-- The small-tilt input is the exact literal Fréchet derivative formulation,
separate from this topology argument. -/
theorem actual_morse_dense_of_small_tilts {U : Set E} (hU : IsOpen U)
    (small : ∀ (F : E → ℝ), ContDiffOn ℝ ∞ F U → ∀ ε : ℝ, 0 < ε →
      ∃ ℓ : Covector E, ‖ℓ‖ < ε ∧
        ∀ x ∈ U, fderiv ℝ (fun y => F y - ℓ y) x = 0 →
          Function.Bijective (fderiv ℝ (fderiv ℝ (fun y => F y - ℓ y)) x)) :
    Dense {p : Potential hU | Morse p} := by
  refine dense_iff_inter_open.mpr (fun W hW hne => ?_)
  obtain ⟨p,hp⟩ := hne
  obtain ⟨⟨F,hF⟩,hp'⟩ := actualPotential_surjective hU p
  change actualPotential hU F hF = p at hp'
  let τ := actualTilt hU F hF
  have h0 : 0 ∈ τ ⁻¹' W := by
    change actualTilt hU F hF 0 ∈ W
    rw [actualTilt_zero, hp']
    exact hp
  obtain ⟨ε,hε,hball⟩ :=
    Metric.mem_nhds_iff.mp ((hW.preimage (continuous_actualTilt hU F hF)).mem_nhds h0)
  obtain ⟨ℓ,hℓ,hm⟩ := small F hF ε hε
  have hB : ℓ ∈ Metric.ball (0 : Covector E) ε := by
    simpa only [Metric.mem_ball, dist_zero_right] using hℓ
  exact ⟨τ ℓ, hball hB, (actualTilt_morse_iff hU F hF ℓ).mpr hm⟩

#print axioms actualTilt_morse_iff
#print axioms continuous_actualTilt
#print axioms tendsto_actualTilt_zero
#print axioms actual_morse_dense_of_small_tilts

end CannasHarness.Smooth.Ch19PotentialJets
