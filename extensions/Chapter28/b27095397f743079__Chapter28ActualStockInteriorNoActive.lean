import CannasHarness.Chapter28ActualStockMomentGlobalSupport
import CannasHarness.Chapter28ActualBookFullMarkedAmbientFactor

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStockInteriorNoActive
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualStockMomentGlobalSupport
open CannasHarness.Chapter28ActualBookFullMarkedAmbientFactor

variable {N I J K E M S Y:Type} [Fintype N] [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "G" => (N→Circle)
local notation "D" => CircleProductModel N
local notation "L" => (J→Circle)
local notation "X" => L×(Y×S)
local notation "V" => (D→L[ℝ]ℝ)
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance freeAtlas : ChartedSpace (CircleProductModel J) L := standardCircleProductChartedSpace J
local instance mixedAtlas : ChartedSpace (CircleProductModel J×(Y×S)) X :=
  prodChartedSpace (CircleProductModel J) L (Y×S) (Y×S)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M] in
/-- If a genuine original marked chart has no active coordinates,
its actual full original orbit is free. The actual subgroup and
integer marked factorization are used, not an infinitesimal proxy. -/
theorem actualStockAffineChart_center_free_of_noActive
    (ψ:SmoothAction D G E M) (μ:M→V)
    (H:Subgroup G) (χ:H≃*(K→Circle)) (ρ:H→*(S≃L[ℝ]S)) (Ψ:S≃L[ℝ](K→ℂ)) (κ:I≃K)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i)
    (hMark:∀a:I→Circle,(χ.symm (fun k↦a (κ.symm k))).val=
      integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (γ:ℝ) (C:ActualStockMixedAffineChart Y B R H ρ Ψ κ γ ψ μ) (hI:IsEmpty I) :
    Injective (fun g:G↦ψ.action g (C.nativeChart (1,0,0))) := by
  let p := C.nativeChart (1,0,0)
  have hfix (g:G) (hg:ψ.action g p=p) : g=1 := by
    obtain ⟨l,h,he⟩ := actualBookFullAmbientFactorization B R hR H χ κ hMark g
    have hOne : h=1 := χ.injective (funext (fun k↦False.elim (hI.false (κ.symm k))))
    have hEq := C.equivariant l h (1,0,0) (C.axis 1)
    have hQ : (l*(1:L),(0:Y),ρ h (0:S))=(l,0,0) :=
      Prod.ext (mul_one l) (Prod.ext rfl (map_zero (ρ h)))
    change C.nativeChart (l*(1:L),(0:Y),ρ h (0:S))=
      ψ.action (actualBookStockFreeMonomial B l*h.val) p at hEq
    rw [hQ,he,hg] at hEq
    have hl : l=1 := congrArg Prod.fst (C.nativeChart.injOn (C.axis l) (C.axis 1) hEq)
    rw [←he,hl,map_one,hOne,Subgroup.coe_one,mul_one]
  intro a b hab
  have hm : ψ.action (b⁻¹*a) p=p := by
    change ψ.action a p=ψ.action b p at hab
    rw [ψ.mul,hab,←ψ.mul,inv_mul_cancel,ψ.one]
  have he := hfix _ hm
  calc
    a=b*(b⁻¹*a) := by rw [←mul_assoc,mul_inv_cancel,one_mul]
    _=b := by rw [he,mul_one]

/-- At an actual interior moment value no active primitive column
can exist: every such column is a nonzero support direction and
its genuine native dual evaluates positively on a nearby covector
inside the same full original range. Thus the actual orbit is free.
This conclusion does not assume a regular-point hypothesis. -/
theorem actualStockAffineChart_interior_noActive_and_free
    (ψ:SmoothAction D G E M) (η:SymplecticForm E M) (μ:M→V)
    (hμ:IsMomentMap ψ η μ) (hCv:Convex ℝ (range μ))
    (H:Subgroup G) (χ:H≃*(K→Circle)) (ρ:H→*(S≃L[ℝ]S)) (Ψ:S≃L[ℝ](K→ℂ)) (κ:I≃K)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i)
    (hMark:∀a:I→Circle,(χ.symm (fun k↦a (κ.symm k))).val=
      integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (γ:ℝ) (hγ:0<γ)
    (hPhase:∀(h:H)(w:S)(k:K),Ψ (ρ h w) k=(χ h k:ℂ)*Ψ w k)
    (C:ActualStockMixedAffineChart Y B R H ρ Ψ κ γ ψ μ)
    (hConn:IsPreconnected (μ ⁻¹' ({μ (C.nativeChart (1,0,0))}:Set V)))
    (hInterior:μ (C.nativeChart (1,0,0))∈interior (range μ)) :
    IsEmpty I ∧ Injective (fun g:G↦ψ.action g (C.nativeChart (1,0,0))) := by
  classical
  let c := μ (C.nativeChart (1,0,0))
  let b := actualBookMarkedNativeBasis R
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hInterior)
  have hI : IsEmpty I := ⟨fun i↦by
    let w : D := b (Sum.inl i)
    let u : V := (b.coord (Sum.inl i)).toContinuousLinearMap
    have hu : u w=1 := by
      change b.repr (b (Sum.inl i)) (Sum.inl i)=1
      rw [Basis.repr_self_apply,if_pos rfl]
    have hz : (∀j:J,b.repr w (Sum.inr j)=0) ∧ (∀i':I,0≤b.repr w (Sum.inl i')) := by
      constructor
      · intro j
        change b.repr (b (Sum.inl i)) (Sum.inr j)=0
        rw [Basis.repr_self_apply]; simp
      · intro i'
        change 0≤b.repr (b (Sum.inl i)) (Sum.inl i')
        rw [Basis.repr_self_apply]; split_ifs <;> norm_num
    have hMax := (actualStockMomentGlobalSupport_iff_markedCoordinates ψ η μ hμ hCv
      H χ ρ Ψ κ B R hR hMark γ hγ hPhase C hConn w).mpr hz
    let t := ε/(‖u‖+1)
    have hp : 0<‖u‖+1 := by positivity
    have ht : 0<t := div_pos hε hp
    have hs : ‖t•u‖<ε := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
      change (ε/(‖u‖+1))*‖u‖<ε
      rw [div_mul_eq_mul_div]
      exact (div_lt_iff₀ hp).mpr (by nlinarith only [hε])
    have hV : c+t•u∈range μ := by
      apply interior_subset
      apply hBall
      rw [Metric.mem_ball,dist_eq_norm]
      change ‖c+t•u-c‖<ε
      simpa only [add_sub_cancel_left] using hs
    obtain ⟨p,hp⟩ := hV
    have hm := hMax p
    change μ p w ≤ c w at hm
    rw [hp,_root_.add_apply,_root_.smul_apply,smul_eq_mul,hu,mul_one] at hm
    linarith only [hm,ht]⟩
  exact ⟨hI,actualStockAffineChart_center_free_of_noActive ψ μ H χ ρ Ψ κ B R hR hMark γ C hI⟩

#print axioms actualStockAffineChart_center_free_of_noActive
#print axioms actualStockAffineChart_interior_noActive_and_free
end CannasHarness.Chapter28ActualStockInteriorNoActive
