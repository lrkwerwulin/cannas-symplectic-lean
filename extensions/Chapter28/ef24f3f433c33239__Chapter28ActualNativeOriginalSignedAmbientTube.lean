import CannasHarness.Chapter28ActualMarkedAmbientSource
import CannasHarness.Chapter28ActualMarkedFullFiberAction
import CannasHarness.Chapter28ActualOriginalHamiltonianMarkingData
import CannasHarness.Chapter28ActualBookMatchedAffineCoframe
import CannasHarness.Chapter28ActualMarkedWholeOrbitSignedJet

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology TopologicalSpace
open LinearMap (BilinForm)
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualNativeOriginalSignedAmbientTube
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualMarkedAmbientSource
open CannasHarness.Chapter28ActualMarkedWholeOrbitSignedJet
open CannasHarness.Chapter28ActualMarkedHamiltonianTubeSelection
open CannasHarness.Chapter28ActualMarkedSymplecticFiber
open CannasHarness.Chapter28ActualMarkedFullFiberAction
open CannasHarness.Chapter28ActualMarkedOriginalSliceAction
open CannasHarness.Chapter28ActualOriginalHamiltonianMarkingData
open CannasHarness.Chapter28ActualBochnerParameterAction
open CannasHarness.Chapter28ActualBochnerInvariantTransverseSlice
open CannasHarness.Chapter28ActualTubeWholeOrbitDifferential
open CannasHarness.Chapter28ActualBookMatchedAffineCoframe
open CannasHarness.Chapter28ActualBookFreeCoframe
open CannasHarness.Chapter28CompactFixedTangentAverage
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K D E G M : Type} [Fintype K] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "L₀" => (K→Circle)
local notation "D₀" => (CircleProductModel K)
local notation "D₀'" => (D₀→L[ℝ]ℝ)
local notation "Iᴸ" => 𝓘(ℝ,D₀)
local notation "IM" => 𝓘(ℝ,E)
local instance stockCharts : ChartedSpace D₀ L₀ := standardCircleProductChartedSpace K
local instance stockLie : LieGroup Iᴸ ∞ L₀ := standardCircleProductLieGroup K

variable (ψ : SmoothAction D G E M) (a : SmoothAction (CircleProductModel K) (K→Circle) E M) (p : M)
  (hp : ∀ g : G,ψ.action g p=p) (Ω : SymplecticForm E M) (W T : Submodule ℝ E)
local notation "Y₀" => (T⊔W : Submodule ℝ E)
local notation "IP" => (Iᴸ.prod 𝓘(ℝ,Y₀))
local notation "β" => actualOriginalMomentBilinear Ω.form
local notation "O" => actualMarkedOrbitJet a p
/-- The true constructed original Bochner–Hamiltonian tube in the
full ambient product. It uses the same complete signed native frame,
the actual entire zero orbit, and the actual linear derivative on the
whole original transverse space. -/
theorem exists_actualNativeOriginalSignedAmbientTube
    (hT : IsCompl T ((β p).orthogonal
      (actualMarkedOrbitJet (D:=D₀) (L:=L₀) a p).toLinearMap.range))
    (hDis : Disjoint T W) (hO : Injective (actualMarkedOrbitJet (D:=D₀) (L:=L₀) a p))
    (hW : ∀ (h:G)(w:W),fixedTangentRepresentation ψ p hp h w.val∈W)
    (hTF : ∀ (h:G)(t:T),fixedTangentRepresentation ψ p hp h t.val=t.val)
    (hTube : ActualMarkedWholeOrbitSignedTube (K:=K) ψ a p hp β
      (actualOriginalMomentBilinear_nondegenerate Ω p) W T hT hDis hO) :
    let sliceSplit := actualMarkedFiberEquiv (actualMarkedOrbitJet (D:=D₀) (L:=L₀) a p) hO
      (β p) (actualOriginalMomentBilinear_nondegenerate Ω p) W T hT hDis
    let rhoFull := actualMarkedOriginalSliceRepresentation ψ p hp Y₀
      (actualMarkedFullFiber_invariant ψ p hp W T hW hTF)
    ∃ E₀ : PartialDiffeomorph IP IM (L₀×Y₀) M ∞,
      (∀ g : L₀,(g,0)∈E₀.source ∧ E₀ (g,(0:Y₀))=a.action g p) ∧
      (∀ (l : L₀)(h : G)(q : L₀×Y₀),q∈E₀.source→
        (l*q.1,rhoFull h q.2)∈E₀.source ∧ E₀ (l*q.1,rhoFull h q.2)=a.action l (ψ.action h (E₀ q))) ∧
      (∀ g : L₀,Surjective
        (fun x : D₀×(D₀'×W)↦(actualStockFreeLeftJet g x.1,sliceSplit x.2))) ∧
      ∀ (l : L₀)(u v : D₀)(x y : D₀'×W),
        let q := (l,(0:Y₀))
        let J : (D₀×Y₀)→L[ℝ]E := mfderiv IP IM E₀ q
        Form.eval₂ Ω.form (E₀ q)
          (J (actualStockFreeLeftJet l u,sliceSplit x)) (J (actualStockFreeLeftJet l v,sliceSplit y)) =
          y.1 u-x.1 v+β p x.2.val y.2.val := by
  let sliceSplit := actualMarkedFiberEquiv (actualMarkedOrbitJet (D:=D₀) (L:=L₀) a p) hO
    (β p) (actualOriginalMomentBilinear_nondegenerate Ω p) W T hT hDis
  let rhoFull := actualMarkedOriginalSliceRepresentation ψ p hp Y₀
    (actualMarkedFullFiber_invariant ψ p hp W T hW hTF)
  obtain ⟨chart,hz,hC,hCenter,V,F,_hV,hV0,hInv,hSrc,_hTgt,hEq,_hTinv,hOrbit,hSigned⟩ := hTube
  let U := actualBochnerSliceOpen Y₀ chart
  let z : U := ⟨0,hz⟩
  letI := actualBochnerParameterMulAction ψ p hp Y₀ chart hC
  let E₀ := actualMarkedAmbientTube U ((1:L₀),z) F
  let inc := actualMarkedAmbientSourceInclusion (L:=L₀) U
  have hAt (l : L₀) : (l,z)∈F.source := by
    rw [hSrc]
    exact ⟨mem_univ _,hV0⟩
  have hZeroVal (l : L₀) : E₀ (l,(0:Y₀))=F (l,z) :=
    actualMarkedAmbientTube_value U ((1:L₀),z) (l,z) F
  refine ⟨E₀,fun l↦⟨actualMarkedAmbientTube_source_of U ((1:L₀),z) (l,z) F (hAt l),
    (hZeroVal l).trans (hOrbit l).1⟩,?_,?_,?_⟩
  · intro l h q hq
    let j0 := actualMarkedAmbientInclusion (D:=D₀) U ((1:L₀),z)
    let w : L₀×U := j0.symm q
    have hq0 : q∈j0.target := hq.1
    have hw : w∈F.source := hq.2
    have he : inc w=q :=
      (actualMarkedAmbientInclusion_value (D:=D₀) U ((1:L₀),z) w).symm.trans (j0.right_inv hq0)
    let wh : L₀×U := (l*w.1,h•w.2)
    have hwh : wh∈F.source := by
      have hVw : w.2∈V := by
        rw [hSrc] at hw
        exact hw.2
      rw [hSrc]
      exact ⟨mem_univ _,(hInv h w.2).mpr hVw⟩
    have heh : inc wh=(l*q.1,rhoFull h q.2) := by
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      apply Prod.ext
      · exact congrArg (fun k : L₀↦l*k) h1
      · change (h•w.2).val=rhoFull h q.2
        exact (actualMarkedFullFiber_agrees_Bochner ψ p hp W T hW hTF chart hC h w.2).trans
          (congrArg (fun t:Y₀↦rhoFull h t) h2)
    rw [←heh,←he]
    have v0 := actualMarkedAmbientTube_value U ((1:L₀),z) w F
    have v1 := actualMarkedAmbientTube_value U ((1:L₀),z) wh F
    refine ⟨actualMarkedAmbientTube_source_of U ((1:L₀),z) wh F hwh,?_⟩
    exact v1.trans ((hEq h l w).trans (congrArg (fun t:M↦a.action l (ψ.action h t)) v0.symm))
  · intro g ξ
    let L := actualTubeLeftJetEquiv (D:=D₀) (Y:=Y₀) z g
    let q := L.symm ξ
    refine ⟨(q.1,(sliceSplit).symm q.2),?_⟩
    change (actualStockFreeLeftJet g q.1,(sliceSplit) ((sliceSplit).symm q.2))=ξ
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (actualBookFreeLeftJet_matches_nativeTube z g q.1 q.2).symm.trans (L.apply_symm_apply ξ)
  · intro l u v x y
    let d : (D₀×Y₀)→L[ℝ]E := mfderiv IP IM (E₀:L₀×Y₀→M) (l,0)
    let J : (D₀×Y₀)→L[ℝ]E := mfderiv IP IM (F:L₀×U→M) (l,z)
    have hj : d=J := actualMarkedAmbientTube_jet U ((1:L₀),z) (l,z) F (hAt l)
    change Form.eval₂ Ω.form (E₀ (l,0))
      (d (actualStockFreeLeftJet l u,sliceSplit x)) (d (actualStockFreeLeftJet l v,sliceSplit y))=_
    have e₀ := actualBookFreeLeftJet_matches_nativeTube z l u (sliceSplit x)
    have e₁ := actualBookFreeLeftJet_matches_nativeTube z l v (sliceSplit y)
    rw [hZeroVal,hj,←e₀,←e₁]
    let Wjet := actualTubeLeftJetEquiv (D:=D₀) (Y:=Y₀) z l
    have h : β (F (l,z)) (J (Wjet (u,sliceSplit x))) (J (Wjet (v,sliceSplit y)))=
        y.1 u-x.1 v+β p x.2.val y.2.val := hSigned l u v x y
    exact (actualOriginalMomentBilinear_eval Ω.form (F (l,z)) _ _).symm.trans h

end CannasHarness.Chapter28ActualNativeOriginalSignedAmbientTube
