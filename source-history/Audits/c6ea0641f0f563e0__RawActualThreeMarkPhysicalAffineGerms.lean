import CannasHarness.Chapter28ActualThreeMarkCanonicalPhysicalGerm

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace RawActualThreeMarkPhysicalAffineGerms
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart
open CannasHarness.Chapter28ActualNativeStockPositiveFree
open CannasHarness.Chapter28ActualGaugeTrueOriginalChartWindow
open CannasHarness.Chapter28ActualCrossMarkRelativeFreeDomain
open CannasHarness.Chapter28ActualThreeMarkMomentOverlap
open CannasHarness.Chapter28ActualThreeMarkAffineGermCocycle
open CannasHarness.Chapter28ActualThreeMarkCanonicalPhysicalGerm
open CannasHarness.Chapter28ActualOriginalChartGaugePhysicalPotential
open CannasHarness.Chapter28ActualPhysicalAffineGerms

local notation "I₀" => Fin 1
local notation "I₁" => Fin 2
local notation "I₂" => Fin 3
local notation "J₀" => Fin 2
local notation "J₁" => Fin 1
local notation "J₂" => Fin 0
local notation "N" => Fin 3
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,Dɢ) ∞ G := standardCircleProductIsManifold N
local notation "D₀" => CircleProductModel J₀
local notation "L₀" => (J₀→Circle)
local notation "F₀" => (J₀→ℝ)
local notation "W₀" => (I₀→Complex)
local notation "X₀" => ActualGaugeStockSpace I₀ J₀
local instance angleAtlas₀ : ChartedSpace D₀ L₀ := standardCircleProductChartedSpace J₀
local instance stockAtlas₀ : ChartedSpace (D₀×(F₀×W₀)) X₀ := prodChartedSpace D₀ L₀ (F₀×W₀) (F₀×W₀)
local notation "D₁" => CircleProductModel J₁
local notation "L₁" => (J₁→Circle)
local notation "F₁" => (J₁→ℝ)
local notation "W₁" => (I₁→Complex)
local notation "X₁" => ActualGaugeStockSpace I₁ J₁
local instance angleAtlas₁ : ChartedSpace D₁ L₁ := standardCircleProductChartedSpace J₁
local instance stockAtlas₁ : ChartedSpace (D₁×(F₁×W₁)) X₁ := prodChartedSpace D₁ L₁ (F₁×W₁) (F₁×W₁)
local notation "D₂" => CircleProductModel J₂
local notation "L₂" => (J₂→Circle)
local notation "F₂" => (J₂→ℝ)
local notation "W₂" => (I₂→Complex)
local notation "X₂" => ActualGaugeStockSpace I₂ J₂
local instance angleAtlas₂ : ChartedSpace D₂ L₂ := standardCircleProductChartedSpace J₂
local instance stockAtlas₂ : ChartedSpace (D₂×(F₂×W₂)) X₂ := prodChartedSpace D₂ L₂ (F₂×W₂) (F₂×W₂)

variable {E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- A rank-three original comparison simultaneously seen by three
different marked active-slot charts. Begin with one true original
point (zero slots allowed), no supplied scalar functions, lifts,
corner, affine-germ representatives or comparison coefficients. -/
theorem raw_actualThreeMarkAffineGerm_at_witnessed_triple
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→V) (hψ:ψ.IsSymplectic η) (hμ:IsMomentMap ψ η μ)
    (A₀:ActualOriginalFullMarkedStockGaugeChart I₀ J₀ ψ μ)
    (A₁:ActualOriginalFullMarkedStockGaugeChart I₁ J₁ ψ μ)
    (A₂:ActualOriginalFullMarkedStockGaugeChart I₂ J₂ ψ μ)
    (hR₀:∀i:I₀⊕J₀,realIntegerLatticePoint (A₀.lattice i)=A₀.realBasis i)
    (hR₁:∀i:I₁⊕J₁,realIntegerLatticePoint (A₁.lattice i)=A₁.realBasis i)
    (hR₂:∀i:I₂⊕J₂,realIntegerLatticePoint (A₂.lattice i)=A₂.realBasis i)
    (b:PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M M ∞)
    (hb:∀g:G,∀x∈b.source,ψ.action g x∈b.source ∧ b (ψ.action g x)=ψ.action g (b x))
    (hbμ:∀x∈b.source,μ (b x)=μ x)
    (hbη:∀x∈b.source,Form.pullback (b:M→M) η.form x=η.form x)
    (q:M) (hq:q∈actualOriginalGaugeChartWindow A₀.affine.nativeChart b∩
      (actualOriginalGaugeChartWindow A₁.affine.nativeChart b∩actualOriginalGaugeChartWindow A₂.affine.nativeChart b)) :
    let U₀ := actualOriginalGaugeChartWindow A₀.affine.nativeChart b
    let U₁ := actualOriginalGaugeChartWindow A₁.affine.nativeChart b
    let U₂ := actualOriginalGaugeChartWindow A₂.affine.nativeChart b
    let Y := μ '' (U₀∩(U₁∩U₂))
    let Y₀₁ := μ '' (U₀∩U₁)
    let Y₁₂ := μ '' (U₁∩U₂)
    let Y₀₂ := μ '' (U₀∩U₂)
    ∃(Q:Set V) (f₀ f₁ f₂:V→ℝ),
      μ q∈Q ∧ Q⊆Y ∧ (interior Q).Nonempty ∧ ActualPhysicalRelativeNeighborhood Y (μ q) Q ∧
      f₀ (μ q)=0 ∧ f₁ (μ q)=0 ∧ f₂ (μ q)=0 ∧
      actualPhysicalAffineGermClass Y₀₁ (μ q) f₀=actualPhysicalAffineGermClass Y₀₁ (μ q) f₁ ∧
      actualPhysicalAffineGermClass Y₁₂ (μ q) f₁=actualPhysicalAffineGermClass Y₁₂ (μ q) f₂ ∧
      actualPhysicalAffineGermClass Y₀₂ (μ q) f₀=actualPhysicalAffineGermClass Y₀₂ (μ q) f₂ ∧
      EqOn (fderivWithin ℝ f₀ Q) (fderivWithin ℝ f₁ Q) Q ∧
      EqOn (fderivWithin ℝ f₁ Q) (fderivWithin ℝ f₂ Q) Q := by
  intro U₀ U₁ U₂ Y Y₀₁ Y₁₂ Y₀₂
  obtain ⟨_,_,_,_,_,_,p₀,p₁,p₂,Q,_,_,_,_,_,hInt,hqQ,hY,hN,hC,_,_,hD₀₁,hD₁₂⟩ :=
    exists_actualThreeMarkSameAnchorPhysicalAffineGerm ψ μ A₀ A₁ A₂ b η hψ hμ hR₀ hR₁ hR₂ hb hbμ hbη q hq
  exact ⟨Q,p₀.physicalScalar,p₁.physicalScalar,p₂.physicalScalar,hqQ,hY,hInt,hN,
    p₀.physicalAnchor_zero.2,p₁.physicalAnchor_zero.2,p₂.physicalAnchor_zero.2,
    hC.class₀₁,hC.class₁₂,hC.class₀₂,hD₀₁,hD₁₂⟩

/-- The new relative affine germ quotient does not collapse a
genuinely quadratic function on an actual neighborhood. -/
theorem raw_quadratic_not_zero_mod_affine_germ :
    actualPhysicalAffineGermClass (Set.univ:Set ℝ) 0 (fun x↦x*x)≠
      actualPhysicalAffineGermClass (Set.univ:Set ℝ) 0 (fun _↦0) := by
  intro he
  obtain ⟨a,O,ho,hz,hE⟩ := (actualPhysicalAffineGermClass_eq_iff (Set.univ:Set ℝ) 0 (fun x↦x*x) (fun _↦0)).mp he
  have h₀ := hE (show (0:ℝ)∈O∩Set.univ from ⟨hz,Set.mem_univ 0⟩)
  have hc : a.1=0 := by simpa [actualPhysicalAffineEval] using h₀.symm
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp ho 0 hz
  let t:ℝ := r/2
  have ht : 0<t := half_pos hr
  have htr : t<r := half_lt_self hr
  have hp : t∈O := hB (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos ht] using htr)
  have hn : -t∈O := hB (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos ht] using htr)
  have hs₁ := hE (show t∈O∩Set.univ from ⟨hp,Set.mem_univ t⟩)
  have hs₂ := hE (show -t∈O∩Set.univ from ⟨hn,Set.mem_univ (-t)⟩)
  have H₁ : t*t=a.2 t := by simpa [actualPhysicalAffineEval,hc] using hs₁
  have H₂ : (-t)*(-t)= -(a.2 t) := by simpa [actualPhysicalAffineEval,hc] using hs₂
  have hPos : 0<t*t := mul_pos ht ht
  nlinarith

#print axioms raw_actualThreeMarkAffineGerm_at_witnessed_triple
#print axioms raw_quadratic_not_zero_mod_affine_germ
end RawActualThreeMarkPhysicalAffineGerms
