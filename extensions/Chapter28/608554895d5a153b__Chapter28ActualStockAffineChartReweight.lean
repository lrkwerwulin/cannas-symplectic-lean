import CannasHarness.Chapter28ActualFullHSliceReweight
import CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualStockAffineChartReweight
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualFullHSliceReweight

variable {J N I K E M S S' Y Y':Type} [Fintype J] [Fintype N] [Fintype K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup S'] [NormedSpace ℝ S']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "X" => (L×(Y×S))
local notation "X'" => (L×(Y'×S'))
local notation "Iₓ" => 𝓘(ℝ,D×(Y×S))
local notation "Iₓ'" => 𝓘(ℝ,D×(Y'×S'))
local notation "Iₘ" => 𝓘(ℝ,E)
local instance nativeAmbientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance nativeAngularAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance nativeMixedAtlas₀ : ChartedSpace (D×(Y×S)) X :=
  prodChartedSpace D L (Y×S) (Y×S)
local instance nativeMixedAtlas₁ : ChartedSpace (D×(Y'×S')) X' :=
  prodChartedSpace D L (Y'×S') (Y'×S')

/-- Genuine diffeomorphism reparametrizing the two linear factors
and leaving the true stock free angles untouched. -/
def actualStockAffineReweightDiffeomorph (f:Y≃L[ℝ]Y') (g:S≃L[ℝ]S') :
    Diffeomorph Iₓ Iₓ' X X' ∞ where
  toEquiv := (Equiv.refl L).prodCongr (f.prodCongr g).toEquiv
  contMDiff_toFun := by
    rw [modelWithCornersSelf_prod (E:=D) (F:=Y×S),modelWithCornersSelf_prod (E:=D) (F:=Y'×S')]
    have h : ContMDiff 𝓘(ℝ,Y×S) 𝓘(ℝ,Y'×S') ∞ (f.prodCongr g) :=
      (f.prodCongr g).contDiff.contMDiff
    exact contMDiff_fst.prodMk (h.comp contMDiff_snd)
  contMDiff_invFun := by
    rw [modelWithCornersSelf_prod (E:=D) (F:=Y×S),modelWithCornersSelf_prod (E:=D) (F:=Y'×S')]
    have h : ContMDiff 𝓘(ℝ,Y'×S') 𝓘(ℝ,Y×S) ∞ (f.symm.prodCongr g.symm) :=
      (f.symm.prodCongr g.symm).contDiff.contMDiff
    exact contMDiff_fst.prodMk (h.comp contMDiff_snd)

/-- Re-express the original marked affine chart in different genuine
native slice and free models, with different positive signed moment
scale. The group, period mark, actual ambient chart image, center,
and original Hamiltonian data are unchanged. This supplies a matched
chart record whenever the original full-H character facts are available. -/
theorem exists_actualStockAffineChart_reweight
    (ψ:SmoothAction Dɢ G E M) (μ:M→Dɢ→L[ℝ]ℝ)
    (H:Subgroup G) (χ:H→(K→Circle))
    (ρ:H→*(S≃L[ℝ]S)) (ρ':H→*(S'≃L[ℝ]S'))
    (F:S≃L[ℝ](K→ℂ)) (F':S'≃L[ℝ](K→ℂ))
    (hF:∀(h:H)(x:S)(k:K),F (ρ h x) k=(χ h k:ℂ)*F x k)
    (hF':∀(h:H)(x:S')(k:K),F' (ρ' h x) k=(χ h k:ℂ)*F' x k)
    (κ:I→K) (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (a b:ℝ) (ha:0<a) (hb:0<b)
    (f:Y≃L[ℝ]Y') (C:ActualStockMixedAffineChart Y' B R H ρ' F' κ b ψ μ) :
    ∃ g:S≃L[ℝ]S', ∃ C₀:ActualStockMixedAffineChart Y B R H ρ F κ a ψ μ,
      (∀x:X,C₀.nativeChart x=C.nativeChart (x.1,f x.2.1,g x.2.2)) ∧
      C₀.nativeChart.target=C.nativeChart.target ∧
      (∀l:L,C₀.nativeChart (l,0,0)=C.nativeChart (l,0,0)) ∧
      C₀.coframe=f.trans C.coframe := by
  let c := Real.sqrt (a/b)
  have hc : 0<c := (actualPositiveActiveScale a b ha hb).1
  have hScale : b*c^2=a := (actualPositiveActiveScale a b ha hb).2
  let g : S≃L[ℝ]S' := actualFullHSliceReweight F F' c hc.ne'
  let e := actualStockAffineReweightDiffeomorph (J:=J) f g
  let Q := e.toPartialDiffeomorph.trans C.nativeChart
  have hs (x:X) : x∈Q.source ↔ e x∈C.nativeChart.source := by
    change x∈(univ:Set X) ∧ e x∈C.nativeChart.source ↔_
    simp only [mem_univ,true_and]
  have hA (l:L) : e (l,0,0)=(l,0,0) := by
    change (l,f 0,g 0)=(l,0,0)
    rw [map_zero,map_zero]
  have hMove (l:L) (h:H) (x:X) :
      e (l*x.1,x.2.1,ρ h x.2.2)=(l*(e x).1,(e x).2.1,ρ' h (e x).2.2) :=
    Prod.ext rfl (Prod.ext rfl (actualFullHSliceReweight_intertwines χ ρ ρ' F F' hF hF'
      c hc.ne' h x.2.2))
  let C₀ : ActualStockMixedAffineChart Y B R H ρ F κ a ψ μ := {
    nativeChart := Q
    coframe := f.trans C.coframe
    lin := C.lin.comp f.toContinuousLinearMap
    tail := C.tail ∘ g
    tail_smooth := C.tail_smooth.comp g.contDiff
    tail_zero := by change C.tail (g 0)=0; rw [map_zero,C.tail_zero]
    axis := by
      intro l
      apply (hs _).2
      rw [hA]
      exact C.axis l
    stable := by
      intro l h p hp
      apply (hs _).2
      rw [hMove]
      exact C.stable l h (e p) ((hs p).1 hp)
    equivariant := by
      intro l h p hp
      change C.nativeChart (e (l*p.1,p.2.1,ρ h p.2.2))=
        ψ.action (actualBookStockFreeMonomial B l*h.val) (C.nativeChart (e p))
      rw [hMove]
      exact C.equivariant l h (e p) ((hs p).1 hp)
    affine := by
      intro p hp
      change μ (C.nativeChart (e p))=μ (C.nativeChart (e (1,0,0)))+
        C.lin (f p.2.1)+C.tail (g p.2.2)
      rw [hA]
      exact C.affine (e p) ((hs p).1 hp)
    linear_free := fun y j↦C.linear_free (f y) j
    linear_active := fun y i↦C.linear_active (f y) i
    tail_active := by
      intro w i
      change C.tail (g w) _=_
      rw [C.tail_active]
      have hG : Complex.normSq (F' (g w) (κ i))=c^2*Complex.normSq (F w (κ i)) :=
        actualFullHSliceReweight_normSq F F' c hc.ne' w (κ i)
      rw [hG,←mul_assoc,hScale]
    }
  refine ⟨g,C₀,(fun _↦rfl),?_,?_,rfl⟩
  · change C.nativeChart.target∩(C.nativeChart.symm:M→X') ⁻¹' (univ:Set X')=C.nativeChart.target
    simp only [preimage_univ,inter_univ]
  · intro l
    change C.nativeChart (e (l,0,0))=C.nativeChart (l,0,0)
    rw [hA]

#print axioms actualStockAffineReweightDiffeomorph
#print axioms exists_actualStockAffineChart_reweight
end CannasHarness.Chapter28ActualStockAffineChartReweight
