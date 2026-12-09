import CannasHarness.CannasSix.Ch18.RawSmoothManifoldFlowGerm

/-! Local uniqueness identifies any genuine whole-time curve with
the native local signed-time map wherever its initial point is in the
latter's neighborhood. Thus the already chosen ambient endpoints
are jointly continuous not just at the zero-time point but on a
true open neighborhood around each such point. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000

noncomputable section
open Set Filter Function Bundle
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.Ch18ChosenLocalUniqueness

open Ch06CompactFlowUniformization Ch18RawLocalGerm

variable {E M Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace Q]

local notation "IE" => 𝓘(ℝ,E)
local notation "IT" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,E))

theorem localFlowGerm_eq_completeCurve
    (X : SmoothVectorField E M) (p : M) (F : LocalFlowGerm X.atPoint p)
    (x : M) (hx : x ∈ F.neighborhood)
    (γ : ℝ → M) (hγ : IsMIntegralCurve (I := IE) γ X.atPoint)
    (hγ₀ : γ 0 = x) :
    EqOn (fun t : ℝ => F.timeMap (t,x)) γ (Ioo (-F.radius) F.radius) := by
  have ht : (0 : ℝ) ∈ Ioo (-F.radius) F.radius := ⟨neg_lt_zero.mpr F.positive,F.positive⟩
  have hX : ContMDiff IE 𝓘(ℝ,E).tangent 1 (fun a => (⟨a,X.atPoint a⟩ : TangentBundle IE M)) :=
    X.smooth.of_le (by simp)
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless ht hX (F.equation x hx)
    (hγ.isMIntegralCurveOn _) ((F.initial x hx).trans hγ₀.symm)

/-- For the original chosen flow, jointly continuous ambient
endpoints on an open neighborhood of each (zero, starting point). -/
theorem completeCurveFamily_locally_jointly_continuous_near_zero
    [FiniteDimensional ℝ E]
    (X : SmoothVectorField E M) (j : Q → M) (hj : Continuous j)
    (Φ : ℝ → Q → M) (hΦ₀ : ∀ x, Φ 0 x = j x)
    (hΦ : ∀ x, IsMIntegralCurve (I := IE) (fun t => Φ t x) X.atPoint) (p : Q) :
    ∀ᶠ z in 𝓝 ((0 : ℝ),p), ContinuousAt (fun w : ℝ × Q => Φ w.1 w.2) z := by
  obtain ⟨F⟩ := exists_localFlowGerm X (j p)
  let A := Ioo (-F.radius) F.radius ×ˢ (j ⁻¹' F.neighborhood)
  let B := Ioo (-F.radius) F.radius ×ˢ F.neighborhood
  have hA : IsOpen A := isOpen_Ioo.prod (F.isOpen_neighborhood.preimage hj)
  have hB : IsOpen B := isOpen_Ioo.prod F.isOpen_neighborhood
  have hAp : ((0 : ℝ),p) ∈ A :=
    ⟨⟨neg_lt_zero.mpr F.positive,F.positive⟩,F.mem_neighborhood⟩
  let J : ℝ × Q → ℝ × M := fun z => (z.1,j z.2)
  have hJ : Continuous J := continuous_fst.prodMk (hj.comp continuous_snd)
  have hEq (z : ℝ × Q) (hz : z ∈ A) : Φ z.1 z.2 = F.timeMap (J z) :=
    (localFlowGerm_eq_completeCurve X (j p) F (j z.2) hz.2 (fun t => Φ t z.2)
      (hΦ z.2) (hΦ₀ z.2) hz.1).symm
  filter_upwards [hA.mem_nhds hAp] with z hz
  have hz' : J z ∈ B := ⟨hz.1,hz.2⟩
  have hF : ContinuousAt F.timeMap (J z) :=
    (F.smooth.contMDiffAt (hB.mem_nhds hz')).continuousAt
  have hc : ContinuousAt (F.timeMap ∘ J) z := hF.comp hJ.continuousAt
  exact hc.congr_of_eventuallyEq (Filter.mem_of_superset (hA.mem_nhds hz) (fun w hw => hEq w hw))

end CannasHarness.Smooth.Ch18ChosenLocalUniqueness
