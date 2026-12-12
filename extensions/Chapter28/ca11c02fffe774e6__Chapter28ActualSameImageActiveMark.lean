import CannasHarness.Chapter28ActiveIntegralSpansMatch
import CannasHarness.Chapter28ActualNativeIntegralSupportBridge

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Chapter28ActualSameImageActiveMark
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualStockMomentGlobalSupport
open CannasHarness.Chapter28ActualNativeIntegralSupportBridge
open CannasHarness.Chapter28ActiveIntegralSpansMatch

variable {N I J I' J' K K':Type} [Fintype N] [Fintype I] [Fintype J]
  [Fintype I'] [Fintype J']
local notation "G" => (N→Circle)
local notation "D" => CircleProductModel N
local notation "Bᵣ" => (D→L[ℝ]ℝ)
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance freeAtlas : ChartedSpace (CircleProductModel J) (J→Circle) :=
  standardCircleProductChartedSpace J
local instance freeAtlas' : ChartedSpace (CircleProductModel J') (J'→Circle) :=
  standardCircleProductChartedSpace J'

omit [Fintype J] [Fintype J'] in
/-- Equality of the *actual integer columns* gives equality of the
embedded groups, with the exact full phase correspondence, not
merely an isogeny or a Lie-algebra equality. -/
theorem actualActivePhase_same_embedded_group
    (B:Basis (I⊕J) ℤ (N→ℤ)) (B':Basis (I'⊕J') ℤ (N→ℤ))
    (H H':Subgroup G) (χ:H≃*(K→Circle)) (χ':H'≃*(K'→Circle)) (κ:I≃K) (κ':I'≃K')
    (e:I'≃I) (he:∀i':I',B' (Sum.inl i')=B (Sum.inl (e i')))
    (hMark:∀a:I→Circle,(χ.symm (fun k↦a (κ.symm k))).val=
      integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (hMark':∀a:I'→Circle,(χ'.symm (fun k↦a (κ'.symm k))).val=
      integerTorusHom (fun n i↦B' (Sum.inl i) n) a) :
    H'=H ∧ ∀a:I'→Circle,(χ'.symm (fun k↦a (κ'.symm k))).val=
      (χ.symm (fun k↦a (e.symm (κ.symm k)))).val := by
  have hphase (a:I'→Circle) : (χ'.symm (fun k↦a (κ'.symm k))).val=
      (χ.symm (fun k↦a (e.symm (κ.symm k)))).val := by
    rw [hMark' a,hMark (fun i↦a (e.symm i))]
    funext n
    change (∏ i':I',a i' ^ B' (Sum.inl i') n)=
      (∏ i:I,a (e.symm i) ^ B (Sum.inl i) n)
    exact Fintype.prod_equiv e _ _ (fun i'↦by rw [he i',e.symm_apply_apply])
  refine ⟨?_,hphase⟩
  apply SetLike.ext
  intro g
  constructor
  · intro hg
    let a : I'→Circle := fun i'↦χ' ⟨g,hg⟩ (κ' i')
    have ea : (fun k↦a (κ'.symm k))=χ' ⟨g,hg⟩ := funext (fun k↦by simp [a])
    have hr := hphase a
    rw [ea,χ'.symm_apply_apply] at hr
    change g=(χ.symm (fun k↦a (e.symm (κ.symm k)))).val at hr
    rw [hr]
    exact (χ.symm (fun k↦a (e.symm (κ.symm k)))).property
  · intro hg
    let a : I'→Circle := fun i'↦χ ⟨g,hg⟩ (κ (e i'))
    have ea : (fun k↦a (e.symm (κ.symm k)))=χ ⟨g,hg⟩ :=
      funext (fun k↦by simp [a])
    have hr := hphase a
    rw [ea,χ.symm_apply_apply] at hr
    change (χ'.symm (fun k↦a (κ'.symm k))).val=g at hr
    rw [←hr]
    exact (χ'.symm (fun k↦a (κ'.symm k))).property

variable {E E' M M' S S' Y Y':Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ,E') ∞ M'] [T2Space M'] [CompactSpace M']
  [NormedAddCommGroup S'] [NormedSpace ℝ S'] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']

/-- Two independently marked genuine affine original Hamiltonian
charts over the same center in the same complete convex moment
image necessarily have precisely the same primitive active integer
columns, up to permutation, and the same embedded full stabilizer
group and its phases in the unchanged stock torus. No identification
of the free complements is assumed or concluded. -/
theorem actualOriginalSameMomentImage_matchesActiveMark
    (ψ:SmoothAction D G E M) (η:SymplecticForm E M)
    (μ:M→Bᵣ) (hμ:IsMomentMap ψ η μ) (hCv:Convex ℝ (range μ))
    (H:Subgroup G) (χ:H≃*(K→Circle)) (ρ:H→*(S≃L[ℝ]S))
    (Ψ:S≃L[ℝ](K→ℂ)) (κ:I≃K) (B:Basis (I⊕J) ℤ (N→ℤ))
    (R:Basis (I⊕J) ℝ (N→ℝ)) (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i)
    (hMark:∀a:I→Circle,(χ.symm (fun k↦a (κ.symm k))).val=
      integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (γ:ℝ) (hγ:0<γ)
    (hPhase:∀(h:H)(w:S)(k:K),Ψ (ρ h w) k=(χ h k:ℂ)*Ψ w k)
    (C:ActualStockMixedAffineChart Y B R H ρ Ψ κ γ ψ μ)
    (hConn:IsPreconnected (μ ⁻¹' ({μ (C.nativeChart (1,0,0))}:Set Bᵣ)))
    (ψ':SmoothAction D G E' M') (η':SymplecticForm E' M')
    (μ':M'→Bᵣ) (hμ':IsMomentMap ψ' η' μ')
    (H':Subgroup G) (χ':H'≃*(K'→Circle)) (ρ':H'→*(S'≃L[ℝ]S'))
    (Ψ':S'≃L[ℝ](K'→ℂ)) (κ':I'≃K') (B':Basis (I'⊕J') ℤ (N→ℤ))
    (R':Basis (I'⊕J') ℝ (N→ℝ)) (hR':∀i:I'⊕J',realIntegerLatticePoint (B' i)=R' i)
    (hMark':∀a:I'→Circle,(χ'.symm (fun k↦a (κ'.symm k))).val=
      integerTorusHom (fun n i↦B' (Sum.inl i) n) a)
    (γ':ℝ) (hγ':0<γ')
    (hPhase':∀(h:H')(w:S')(k:K'),Ψ' (ρ' h w) k=(χ' h k:ℂ)*Ψ' w k)
    (C':ActualStockMixedAffineChart Y' B' R' H' ρ' Ψ' κ' γ' ψ' μ')
    (hConn':IsPreconnected (μ' ⁻¹' ({μ' (C'.nativeChart (1,0,0))}:Set Bᵣ)))
    (hImage:range μ=range μ') (hCenter:μ (C.nativeChart (1,0,0))=μ' (C'.nativeChart (1,0,0))) :
    ∃ e:I'≃I,(∀i':I',B' (Sum.inl i')=B (Sum.inl (e i'))) ∧
      H'=H ∧ ∀a:I'→Circle,(χ'.symm (fun k↦a (κ'.symm k))).val=
        (χ.symm (fun k↦a (e.symm (κ.symm k)))).val := by
  classical
  let c := μ (C.nativeChart (1,0,0))
  let c' := μ' (C'.nativeChart (1,0,0))
  have hs (v:D) : (∀x:M,μ x v≤c v) ↔ ∀x:M',μ' x v≤c' v := by
    constructor
    · intro h x
      have hx : μ' x∈range μ := by rw [hImage]; exact mem_range_self x
      obtain ⟨y,hy⟩:=hx
      change μ' x v≤μ' (C'.nativeChart (1,0,0)) v
      rw [←hy,←hCenter]
      exact h y
    · intro h x
      have hx : μ x∈range μ' := by rw [←hImage]; exact mem_range_self x
      obtain ⟨y,hy⟩:=hx
      change μ x v≤μ (C.nativeChart (1,0,0)) v
      rw [←hy,hCenter]
      exact h y
  have hCv' : Convex ℝ (range μ') := hImage ▸ hCv
  have h₀ := actualStockMomentGlobalSupport_iff_markedCoordinates
    ψ η μ hμ hCv H χ ρ Ψ κ B R hR hMark γ hγ hPhase C hConn
  have h₁ := actualStockMomentGlobalSupport_iff_markedCoordinates
    ψ' η' μ' hμ' hCv' H' χ' ρ' Ψ' κ' B' R' hR' hMark' γ' hγ' hPhase' C' hConn'
  have hs₀ (i':I') :
      (∀j:J,B.repr (B' (Sum.inl i')) (Sum.inr j)=0) ∧
      (∀i:I,0≤B.repr (B' (Sum.inl i')) (Sum.inl i)) := by
    let z := B' (Sum.inl i')
    let v := actualStockPeriodExponentialJet (realIntegerLatticePoint z)
    have hv : v=actualBookMarkedNativeBasis R' (Sum.inl i') := by
      rw [actualBookMarkedNativeBasis_apply,←hR']
    have ha := (h₁ v).mpr ⟨fun j'↦by rw [hv,Basis.repr_self_apply]; simp,
      fun i'₀↦by rw [hv,Basis.repr_self_apply]; split_ifs <;> norm_num⟩
    have hb := (h₀ v).mp ((hs v).mpr ha)
    refine ⟨fun j↦?_,fun i↦?_⟩
    · have he := (actualStockPeriodJet_repr_integral_coordinates B R hR z (Sum.inr j)).symm.trans (hb.1 j)
      exact_mod_cast he
    · have he := hb.2 i
      rw [actualStockPeriodJet_repr_integral_coordinates B R hR z (Sum.inl i)] at he
      exact_mod_cast he
  have hs₁ (i:I) :
      (∀j':J',B'.repr (B (Sum.inl i)) (Sum.inr j')=0) ∧
      (∀i':I',0≤B'.repr (B (Sum.inl i)) (Sum.inl i')) := by
    let z := B (Sum.inl i)
    let v := actualStockPeriodExponentialJet (realIntegerLatticePoint z)
    have hv : v=actualBookMarkedNativeBasis R (Sum.inl i) := by
      rw [actualBookMarkedNativeBasis_apply,←hR]
    have ha := (h₀ v).mpr ⟨fun j↦by rw [hv,Basis.repr_self_apply]; simp,
      fun i₀↦by rw [hv,Basis.repr_self_apply]; split_ifs <;> norm_num⟩
    have hb := (h₁ v).mp ((hs v).mp ha)
    refine ⟨fun j'↦?_,fun i'↦?_⟩
    · have he := (actualStockPeriodJet_repr_integral_coordinates B' R' hR' z (Sum.inr j')).symm.trans (hb.1 j')
      exact_mod_cast he
    · have he := hb.2 i'
      rw [actualStockPeriodJet_repr_integral_coordinates B' R' hR' z (Sum.inl i')] at he
      exact_mod_cast he
  obtain ⟨e,he⟩ := actualMarkedActiveIntegralColumns_same B B'
    (fun i'↦(hs₀ i').1) (fun i↦(hs₁ i).1) (fun i i'↦(hs₀ i').2 i) (fun i' i↦(hs₁ i).2 i')
  exact ⟨e,he,actualActivePhase_same_embedded_group B B' H H' χ χ' κ κ' e he hMark hMark'⟩

#print axioms actualActivePhase_same_embedded_group
#print axioms actualOriginalSameMomentImage_matchesActiveMark
end CannasHarness.Chapter28ActualSameImageActiveMark
