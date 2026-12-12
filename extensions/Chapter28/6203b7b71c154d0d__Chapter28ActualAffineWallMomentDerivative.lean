import CannasHarness.Chapter28ActualAffineWallMomentSection
import CannasHarness.Chapter27NativeMomentCriticalComponents

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualAffineWallMomentDerivative
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27GeneralConvexity
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualAffineMomentWallsStabilizer
open CannasHarness.Chapter28ActualAffineWallMomentSection

variable {J N I K E M S Y : Type}
  [Fintype J] [Fintype N] [Fintype K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "X" => (L×(Y×S))
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "Iᵥ" => 𝓘(ℝ,V)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local instance stockAmbient : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockAngular : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockMixed : ChartedSpace (D×(Y×S)) X := prodChartedSpace D L (Y×S) (Y×S)

omit [Fintype K] in
/-- A retained true wall annihilates the entire native derivative,
not just the derivatives of selected fiber curves. Multiplying by
the nonzero signed scale gives the actual local extremum independently
of the orientation convention. -/
theorem actualStockAffineWall_differential_annihilates
    (ψ:SmoothAction Dɢ G E M) (μ:M→V) (hμ:ContMDiff Iₘ Iᵥ ∞ μ)
    (H:Subgroup G) (ρ:H→*(S≃L[ℝ]S)) (Ψ:S≃L[ℝ](K→ℂ))
    (κ:I≃K) (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (γ:ℝ) (hγ:γ≠0) (chart:ActualStockMixedAffineChart Y B R H ρ Ψ κ γ ψ μ)
    (p:M) (hp:p∈chart.nativeChart.target)
    (i:I) (hi:i∈actualAffineMomentWalls R (μ (chart.nativeChart (1,0,0))) (μ p)) (u:E) :
    (show V from (mfderiv Iₘ Iᵥ μ p:E→L[ℝ]V) u) (actualBookMarkedNativeBasis R (Sum.inl i))=0 := by
  let v := actualBookMarkedNativeBasis R (Sum.inl i)
  let c := μ (chart.nativeChart (1,0,0))
  have hP : μ p v=c v := by
    change μ p (actualBookMarkedNativeBasis R (Sum.inl i))=c (actualBookMarkedNativeBasis R (Sum.inl i))
    rw [actualBookMarkedNativeBasis_apply]
    exact hi
  let ℓ : V→L[ℝ]ℝ := γ • ContinuousLinearMap.apply ℝ ℝ v
  let f : M→ℝ := ℓ ∘ μ
  have hf : ContMDiff Iₘ Iᵣ ∞ f := ℓ.contDiff.contMDiff.comp hμ
  have hmax : IsLocalMax f p := by
    filter_upwards [chart.nativeChart.open_target.mem_nhds hp] with q hq
    let x := chart.nativeChart.symm q
    have hx : x∈chart.nativeChart.source := chart.nativeChart.symm.map_source hq
    have hq₀ : chart.nativeChart x=q := chart.nativeChart.right_inv hq
    have hQ : μ q v=c v-γ*Complex.normSq (Ψ x.2.2 (κ i)) := by
      have h := actualAffineChart_signed_component_value ψ μ H ρ Ψ κ B R γ chart x hx i
      change μ (chart.nativeChart x) v=c v-γ*Complex.normSq (Ψ x.2.2 (κ i)) at h
      rwa [hq₀] at h
    change γ*μ q v≤γ*μ p v
    rw [hQ,hP,mul_sub]
    exact sub_le_self _ (by
      rw [←mul_assoc]
      exact mul_nonneg (mul_self_nonneg γ) (Complex.normSq_nonneg _))
  have hz := native_local_max_derivative_zero f hf p hmax
  have hℓ : HasMFDerivAt Iᵥ Iᵣ ℓ (μ p) ℓ := ℓ.hasFDerivAt.hasMFDerivAt
  have hJ := hℓ.comp p (hμ.mdifferentiableAt (by simp)).hasMFDerivAt
  have hD : ℓ.comp (mfderiv Iₘ Iᵥ μ p:E→L[ℝ]V)=0 := hJ.mfderiv.symm.trans hz
  have h := congrArg (fun T:E→L[ℝ]ℝ↦T u) hD
  change γ*((show V from (mfderiv Iₘ Iᵥ μ p:E→L[ℝ]V) u) v)=0 at h
  exact (mul_eq_zero.mp h).resolve_left hγ

/-- Exact image of the true native moment differential: the
annihilator of the retained original period directions. The
reverse inclusion is obtained by differentiating the genuinely
constructed local relative-face section. -/
theorem actualStockAffineWall_moment_differential_range
    (ψ:SmoothAction Dɢ G E M) (μ:M→V) (hμ:ContMDiff Iₘ Iᵥ ∞ μ)
    (H:Subgroup G) (ρ:H→*(S≃L[ℝ]S)) (Ψ:S≃L[ℝ](K→ℂ))
    (κ:I≃K) (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (γ:ℝ) (hγ:γ≠0) (chart:ActualStockMixedAffineChart Y B R H ρ Ψ κ γ ψ μ)
    (p:M) (hp:p∈chart.nativeChart.target) (a:V) :
    let W := actualAffineMomentWalls R (μ (chart.nativeChart (1,0,0))) (μ p)
    a∈(mfderiv Iₘ Iᵥ μ p:E→L[ℝ]V).toLinearMap.range ↔
      ∀i∈W,a (actualBookMarkedNativeBasis R (Sum.inl i))=0 := by
  let c := μ p
  let W := actualAffineMomentWalls R (μ (chart.nativeChart (1,0,0))) c
  let d : E→L[ℝ]V := mfderiv Iₘ Iᵥ μ p
  change a∈d.toLinearMap.range ↔ ∀i∈W,a (actualBookMarkedNativeBasis R (Sum.inl i))=0
  constructor
  · rintro ⟨u,rfl⟩ i hi
    exact actualStockAffineWall_differential_annihilates ψ μ hμ H ρ Ψ κ B R γ hγ chart p hp i hi u
  · intro ha
    obtain ⟨U,σ,hU,hc,hσ,hσ₀,hProp⟩ := exists_actualStockAffineWall_momentSection ψ μ H ρ Ψ κ
      B R γ hγ chart p hp
    let A : ℝ→L[ℝ]V := (ContinuousLinearMap.id ℝ ℝ).smulRight a
    let f (t:ℝ) : V := c+A t
    have hf₀ : f 0=c := by simp [f]
    have hF : HasMFDerivAt Iᵣ Iᵥ f 0 A := (A.hasFDerivAt.const_add c).hasMFDerivAt
    have hEvt : ∀ᶠt:ℝ in 𝓝 (0:ℝ),f t∈U := by
      have hU₀ : U∈𝓝 (f 0) := hf₀.symm ▸ hU.mem_nhds hc
      exact hF.continuousAt hU₀
    have hEvtEq : ((μ ∘ σ) ∘ f) =ᶠ[𝓝 (0:ℝ)] f := by
      filter_upwards [hEvt] with t ht
      obtain ⟨_,_,_,_,_,hR⟩ := hProp (f t) ht
      apply hR.mpr
      intro i hi
      change (c+t•a) (actualBookMarkedNativeBasis R (Sum.inl i))=
        c (actualBookMarkedNativeBasis R (Sum.inl i))
      simp only [add_apply,smul_apply,smul_eq_mul,ha i hi,mul_zero,add_zero]
    let s : V→L[ℝ]E := mfderiv Iᵥ Iₘ σ c
    have hs : HasMFDerivAt Iᵥ Iₘ σ c s :=
      ((hσ.contMDiffAt (hU.mem_nhds hc)).mdifferentiableAt (by simp)).hasMFDerivAt
    have hd : HasMFDerivAt Iₘ Iᵥ μ (σ c) d := by
      rw [hσ₀]
      exact (hμ.mdifferentiableAt (by simp)).hasMFDerivAt
    have hA : HasMFDerivAt Iᵥ Iᵥ (μ ∘ σ) (f 0) (d.comp s) :=
      hf₀.symm ▸ hd.comp c hs
    have hD := (hA.comp (0:ℝ) hF).mfderiv.symm.trans
      (hF.congr_of_eventuallyEq hEvtEq).mfderiv
    have h₁ : A 1=a := by simp [A]
    have h := congrArg (fun T:ℝ→L[ℝ]V↦T 1) hD
    change d (s (A 1))=A 1 at h
    rw [h₁] at h
    exact ⟨s a,h⟩

#print axioms actualStockAffineWall_differential_annihilates
#print axioms actualStockAffineWall_moment_differential_range
end CannasHarness.Chapter28ActualAffineWallMomentDerivative
