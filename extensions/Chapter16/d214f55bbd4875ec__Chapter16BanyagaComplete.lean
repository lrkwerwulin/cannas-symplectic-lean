import CannasHarness.Chapter07GlobalPencilTransport

/-! Full original compact Moser I (Theorem7.2) and Banyaga (Theorem16.2).
The native closed-time field and actual compact global solver construct
the isotopy; genuine pullback differentiation proves its transport law.
Hausdorffness is explicit, as in the textbook meaning of manifold. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch16BanyagaComplete
open Ch16BanyagaPencil Ch07PencilMoserField Ch07GlobalPencilTransport
open Ch10GrayFlowCoordinateRepair
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]

private theorem scalar_constant_closed (f : ℝ → ℝ)
    (hf : ContinuousOn f timeInterval)
    (hd : ∀ s∈Ioo (0:ℝ) 1, HasDerivAt f 0 s)
    (t : ℝ) (ht : t∈timeInterval) : f t=f 0 := by
  rcases eq_or_lt_of_le ht.1 with hz | hpos
  · exact congrArg f hz.symm
  have hcc : Icc (0:ℝ) t⊆timeInterval := Icc_subset_Icc_right ht.2
  have hoo : Ioo (0:ℝ) t⊆Ioo (0:ℝ) 1 := Ioo_subset_Ioo_right ht.2
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope f (fun _ => (0:ℝ)) hpos
    (hf.mono hcc) (fun z hz => hd z (hoo hz))
  have hh : (f t-f 0)/(t-0)=0 := he.symm
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hh).resolve_right (sub_ne_zero.mpr hpos.ne'))

theorem observed_zero (w₀ w₁ : SymplecticForm E M)
    (ρ : Isotopy E M) (x : M) (u v : E) :
    observed w₀ w₁ ρ x u v 0 = Form.eval₂ w₀.form x u v := by
  have he : (ρ.atTime 0 : M → M)=id := funext ρ.starts
  unfold observed
  rw [(pencil_endpoints w₀ w₁).1,he]
  simp only [id_eq,mfderiv_id,ContinuousLinearMap.id_apply]

/-- Every actual integrating isotopy of the derived field has the
literal two-form pullback law, including BOTH original endpoints. -/
theorem actual_pencil_transport (w₀ w₁ : SymplecticForm E M)
    (hW : ∀ t∈timeInterval,(pencil w₀ w₁ t).IsSymplectic)
    (α : Form E M 1) (hα : α.IsSmooth)
    (hExact : Form.IsExteriorDerivative (w₀.form-w₁.form) α)
    (ρ : Isotopy E M)
    (hFlow : SolvesIsotopyOn ρ (nativeField w₀ w₁ hW α) (Ioo (0:ℝ) 1))
    (t : ℝ) (ht : t∈timeInterval) :
    (pencil w₀ w₁ t).pullback (ρ.atTime t)=w₀.form := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro vs
  have hv : vs=![vs 0,vs 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  have H := scalar_constant_closed (observed w₀ w₁ ρ x (vs 0) (vs 1))
    (observed_continuousOn w₀ w₁ ρ x (vs 0) (vs 1))
    (fun s hs => observed_hasDerivAt_zero w₀ w₁ hW α hα hExact ρ hFlow x (vs 0) (vs 1) hs) t ht
  rw [observed_zero] at H
  change ((pencil w₀ w₁ t (ρ.atTime t x)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ρ.atTime t) x)) ![vs 0,vs 1] = _
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hvec : (fun i : Fin 2 => mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ρ.atTime t) x (![vs 0,vs 1] i)) =
      ![mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ρ.atTime t) x (vs 0),
        mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ρ.atTime t) x (vs 1)] := by
    funext i
    fin_cases i <;> rfl
  change (pencil w₀ w₁ t (ρ.atTime t x)) (fun i =>
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ρ.atTime t) x (![vs 0,vs 1] i)) = _
  rw [hvec]
  exact H

/-- Cannas Theorem7.2, original compact Moser Version I: actual global
C∞ isotopy, not an assumed flow and not merely a neighborhood result. -/
theorem moser_theorem_7_2 [T2Space M] [CompactSpace M]
    (w₀ w₁ : SymplecticForm E M) : moserLinearStatement w₀ w₁ := by
  intro hC hW
  obtain ⟨α,hα,hExact⟩ := hC
  obtain ⟨ρ,hρ⟩ := exists_actual_pencil_integrating_isotopy w₀ w₁ hW α hα
  exact ⟨ρ,fun t ht => actual_pencil_transport w₀ w₁ hW α hα hExact ρ hρ t ht⟩

theorem cohomologous_common_compatible_stronglyIsotopic [T2Space M] [CompactSpace M]
    (w₀ w₁ : SymplecticForm E M) (J : AlmostComplexStructure E M)
    (h₀ : J.IsCompatible w₀) (h₁ : J.IsCompatible w₁)
    (hC : Form.Cohomologous (k := 1) w₀.form w₁.form) :
    StronglyIsotopic w₀ w₁ := by
  have hW : ∀ t∈timeInterval,(pencil w₀ w₁ t).IsSymplectic := fun t ht =>
    ⟨pencil_smooth w₀ w₁ t,pencil_closed w₀ w₁ t,
      pencil_nondegenerate_of_compatible w₀ w₁ J h₀ h₁ t ht⟩
  obtain ⟨ρ,hρ⟩ := moser_theorem_7_2 w₀ w₁ hC hW
  refine ⟨ρ,?_⟩
  have H := hρ 1 (show (1:ℝ)∈timeInterval from ⟨zero_le_one,le_rfl⟩)
  change (pencil w₀ w₁ 1).pullback (ρ.atTime 1)=w₀.form at H
  rwa [(pencil_endpoints w₀ w₁).2] at H

/-- Cannas Theorem16.2 (Banyaga), literal native original statement.
Integrability/common-J Kähler positivity and difference-exact cohomology
are the source hypotheses. No Moser transport/provider remains assumed. -/
theorem banyaga_theorem_16_2 [T2Space M] [CompactSpace M]
    (J : AlmostComplexStructure E M) (w₀ w₁ : SymplecticForm E M) :
    banyagaStatement J w₀ w₁ := by
  intro h₀ h₁ hC
  obtain ⟨ρ,hρ⟩ := cohomologous_common_compatible_stronglyIsotopic w₀ w₁ J
    h₀.compatible h₁.compatible hC
  exact ⟨ρ.atTime 1,hρ⟩

#print axioms actual_pencil_transport
#print axioms moser_theorem_7_2
#print axioms cohomologous_common_compatible_stronglyIsotopic
#print axioms banyaga_theorem_16_2
end CannasHarness.Smooth.Ch16BanyagaComplete
