import CannasHarness.Chapter28ActualBookFullMarkedAmbientFactor

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualAffineOrbitStabilizer
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualBookFullMarkedAmbientFactor

variable {J N I K E M S Y : Type}
  [Fintype J] [Fintype N] [Fintype I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "X" => (L×(Y×S))
local instance stockAmbient : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockAngular : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockMixed : ChartedSpace (D×(Y×S)) X := prodChartedSpace D L (Y×S) (Y×S)

omit [Fintype J] [Fintype I] [Fintype N] in
/-- The original slice representation fixes precisely when its
characters on the nonzero complex coordinates are trivial. -/
theorem actualAffineSlice_fixes_iff_nonzero_character
    (H:Subgroup G) (χ:H≃*(K→Circle)) (ρ:H→*(S≃L[ℝ]S)) (Ψ:S≃L[ℝ](K→ℂ))
    (hPhase:∀(h:H)(w:S)(k:K),Ψ (ρ h w) k=(χ h k:ℂ)*Ψ w k)
    (h:H) (w:S) :
    ρ h w=w ↔ ∀ k:K, Ψ w k≠0 → χ h k=1 := by
  constructor
  · intro he k hn
    have heq := hPhase h w k
    rw [he] at heq
    have hp : (χ h k:ℂ)*Ψ w k=(1:ℂ)*Ψ w k := heq.symm.trans (one_mul _).symm
    exact Subtype.ext (mul_right_cancel₀ hn hp)
  · intro he
    apply Ψ.injective
    funext k
    rw [hPhase]
    by_cases hz : Ψ w k=0
    · rw [hz,mul_zero]
    · rw [he k hz,Circle.coe_one,one_mul]

/-- Every nearby stabilizer is identified in the original ambient
stock torus, not merely its Lie algebra or dimension. In particular
no complementary phase can fix a point of this true chart. -/
theorem actualStockAffineChart_stabilizer_iff_character
    (ψ:SmoothAction Dɢ G E M) (μ:M→Dɢ→L[ℝ]ℝ)
    (H:Subgroup G) (χ:H≃*(K→Circle)) (ρ:H→*(S≃L[ℝ]S)) (Ψ:S≃L[ℝ](K→ℂ))
    (κ:I≃K) (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i)
    (hMark:∀a:I→Circle,(χ.symm (fun k↦a (κ.symm k))).val=
      integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (hPhase:∀(h:H)(w:S)(k:K),Ψ (ρ h w) k=(χ h k:ℂ)*Ψ w k)
    (γ:ℝ) (chart:ActualStockMixedAffineChart Y B R H ρ Ψ κ γ ψ μ)
    (x:X) (hx:x∈chart.nativeChart.source) (g:G) :
    g∈ψ.stabilizer (chart.nativeChart x) ↔
      ∃ h:H, h.val=g ∧ ∀ k:K, Ψ x.2.2 k≠0 → χ h k=1 := by
  constructor
  · intro hg
    change ψ.action g (chart.nativeChart x)=chart.nativeChart x at hg
    obtain ⟨l,h,hg0⟩ := actualBookFullAmbientFactorization B R hR H χ κ hMark g
    have he := chart.equivariant l h x hx
    rw [hg0,hg] at he
    have hCoord := chart.nativeChart.toPartialEquiv.injOn (chart.stable l h x hx) hx he
    have hl : l=1 := mul_right_cancel ((congrArg Prod.fst hCoord).trans (one_mul x.1).symm)
    have hρ : ρ h x.2.2=x.2.2 := congrArg (fun y:X↦y.2.2) hCoord
    rw [hl,map_one,one_mul] at hg0
    exact ⟨h,hg0,(actualAffineSlice_fixes_iff_nonzero_character H χ ρ Ψ hPhase h x.2.2).mp hρ⟩
  · rintro ⟨h,rfl,hfix⟩
    have hρ := (actualAffineSlice_fixes_iff_nonzero_character H χ ρ Ψ hPhase h x.2.2).mpr hfix
    have he := chart.equivariant 1 h x hx
    change chart.nativeChart (1*x.1,x.2.1,ρ h x.2.2)=
      ψ.action (actualBookStockFreeMonomial B 1*h.val) (chart.nativeChart x) at he
    rw [one_mul,hρ,map_one,one_mul] at he
    exact he.symm

#print axioms actualAffineSlice_fixes_iff_nonzero_character
#print axioms actualStockAffineChart_stabilizer_iff_character
end CannasHarness.Chapter28ActualAffineOrbitStabilizer
