import CannasHarness.Chapter28ActualSameSliceFixedDualComplement
import CannasHarness.Chapter28ActualPrimitiveWeightLineAction
import CannasHarness.Chapter28ActualStockAxisGeometry

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module BigOperators
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalBookTransverseLinearFrame
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualOriginalIntegralSliceCharacterBasis
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28ActualOriginalWeightComplementFixed
open CannasHarness.Chapter28ActualSameSliceFixedDualComplement
open CannasHarness.Chapter28ActualPrimitiveWeightLineAction
open CannasHarness.Chapter28ActualStockAxisGeometry

variable {I J K N I' J' E M:Type} [Fintype I] [DecidableEq I] [Fintype K] [Fintype N]
  [Fintype I'] [DecidableEq I']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation U "ᵒ[" B "]" => Submodule.orthogonalBilin B U
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N

def actualBookReindexPhase (e:I'≃K) : (K→Circle)≃*(I'→Circle) where
  toFun f i := f (e i)
  invFun g k := g (e.symm k)
  left_inv f := funext (fun k↦congrArg f (e.apply_symm_apply k))
  right_inv g := funext (fun i↦congrArg g (e.symm_apply_apply i))
  map_mul' _ _ := rfl

/-- The exact matched actual original complex frame extends from
its weight generators to every vector, and the true isotropic
radial complement for this same W is pointwise fixed. This builds
the actual transverse native linear embedding in the literal book
mark, with positive original slice area and complementary range. -/
theorem exists_actualOriginalBookTransverseLinearFrame
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*(I→Circle)) (hMark:∀c:I→Circle,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (W:Submodule ℝ E) (Q:↥(ψ.stabilizer p)→*(W≃L[ℝ]W)) (P:NativeCompatibleHermitianData W)
    {φ:K→↥(ψ.stabilizer p)→ₜ*Circle} {A:Matrix K I ℤ} (L:ActualIntegralSliceCharacterBasis χ φ A)
    (hSplit:let U := (mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1:Dɢ→L[ℝ]E).toLinearMap.range
      U⊔W=Uᵒ[actualNativeOrbitBilinear Ω.form p])
    (hP:P.B=(actualNativeOrbitBilinear Ω.form p).restrict W)
    (hQ:∀(h:ψ.stabilizer p)(w:W),(Q h w).val=(mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) w.val)
    (B:Basis (I'⊕J') ℤ (N→ℤ)) (e:I'≃K)
    (hF:∀a:I'→Circle,(L.fullPhase.symm (fun k↦a (e.symm k))).val=actualMarkedActiveDiskMonomial B a) :
    letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
    ∀(b:Basis K ℂ W),
      (∀(k:K)(h:ψ.stabilizer p),Q h (b k)=(L.fullPhase h k:ℂ) • b k) →
      let U := (mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1:Dɢ→L[ℝ]E).toLinearMap.range
      let Ωp := actualNativeOrbitBilinear Ω.form p
      ∃ (Y:Submodule ℝ E)(T:(Y×(I'→ℂ))→L[ℝ]E)
        (χ':ψ.stabilizer p≃*(I'→Circle)),
        (∀a:I'→Circle,(χ'.symm a).val=actualMarkedActiveDiskMonomial B a) ∧
        Y≤Wᵒ[Ωp] ∧ Y≤Yᵒ[Ωp] ∧ IsCompl U T.toLinearMap.range ∧ Injective T ∧
        (∀ a:I'→Circle,∀x:Y×(I'→ℂ),
          T (actualStockTransverseRotation Y a x)=
            (mfderiv Iₘ Iₘ (ψ.action (actualMarkedActiveDiskMonomial B a)) p:E→L[ℝ]E) (T x)) ∧
        (∀ i:I',∀z:ℂ,T (actualStockMomentAxisInclude (Y:=Y) i z)=(z • b (e i):W).val) ∧
        ∀i:I',0<Ωp (T (actualStockMomentAxisInclude (Y:=Y) i 1))
                       (T (actualStockMomentAxisInclude (Y:=Y) i Complex.I)) := by
  letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
  letI : IsScalarTower ℝ ℂ W := nativeJComplexScalarTower P.J P.square_neg
  intro b hb
  let U := (mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1:Dɢ→L[ℝ]E).toLinearMap.range
  let Ωp := actualNativeOrbitBilinear Ω.form p
  obtain ⟨hWZ,hFix,_hLinear⟩ := actualOriginalSameWeightComplement_fixes ψ p C χ hMark Ω hψ W P
    hSplit hP (fun h w↦(hQ h w) ▸ (Q h w).property)
  have hU : U≤Uᵒ[Ωp] := actualOriginalNativeOrbit_isotropic ψ Ω μ hμ p
  obtain ⟨Y,hYZ,hYi,hYW,hCompl,_hZ⟩ :=
    exists_sameSliceIsotropicSupplement Ωp (actualNativeOrbitBilinear_alt Ω.form p)
      (actualNativeOrbitBilinear_nondegenerate Ω p) U W hU hSplit hWZ
  let χ' := L.fullPhase.toMulEquiv.trans (actualBookReindexPhase e)
  let b' := b.reindex e.symm
  let Ψ : (I'→ℂ)≃L[ℝ]W := (b'.equivFun.symm.restrictScalars ℝ).toContinuousLinearEquiv
  let F := Y×(I'→ℂ)
  let T : F→L[ℝ]E := (Y.subtypeL.comp (ContinuousLinearMap.fst ℝ Y (I'→ℂ)))+
    (W.subtypeL.comp (Ψ.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ Y (I'→ℂ))))
  have hT (x:F) : T x=x.1.val+(Ψ x.2).val := rfl
  have hSum (w:I'→ℂ) : Ψ w=∑ i:I',w i • b (e i) := by
    change b'.equivFun.symm w=_
    rw [Basis.equivFun_symm_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp [b']
  have hRT : T.toLinearMap.range=Y⊔W := by
    ext v
    constructor
    · rintro ⟨x,rfl⟩
      exact Submodule.mem_sup.mpr ⟨x.1.val,x.1.property,(Ψ x.2).val,(Ψ x.2).property,(hT x).symm⟩
    · intro hv
      obtain ⟨y,hy,w,hw,h⟩ := Submodule.mem_sup.mp hv
      refine ⟨(⟨y,hy⟩,Ψ.symm ⟨w,hw⟩),?_⟩
      change y+(Ψ (Ψ.symm ⟨w,hw⟩)).val=v
      rw [Ψ.apply_symm_apply]
      exact h
  have hKer : T.toLinearMap.ker=⊥ := by
    apply bot_unique
    intro x hx
    have h0 : x.1.val+(Ψ x.2).val=0 := hx
    have hLeft := eq_neg_of_add_eq_zero_left h0
    have hXW : x.1.val∈W := hLeft.symm ▸ W.neg_mem (Ψ x.2).property
    have hy : x.1.val=0 := Submodule.disjoint_def.mp hYW _ x.1.property hXW
    have hw : (Ψ x.2).val=0 := by rwa [hy,zero_add] at h0
    apply (Submodule.mem_bot ℝ).mpr
    refine Prod.ext (Subtype.ext hy) ?_
    apply Ψ.injective
    change Ψ x.2=Ψ (0:I'→ℂ)
    rw [map_zero]
    exact Subtype.ext hw
  have hMark' : ∀a:I'→Circle,(χ'.symm a).val=actualMarkedActiveDiskMonomial B a := hF
  have hAxis (i:I') (z:ℂ) :
      T (actualStockMomentAxisInclude (Y:=Y) i z)=(z • b (e i):W).val := by
    let w : I'→ℂ := Pi.single i z
    change (0:E)+(Ψ w).val=(z • b (e i):W).val
    rw [zero_add,hSum]
    have h : (∑ j:I',w j • b (e j))=z • b (e i) := by
      rw [Finset.sum_eq_single i]
      · simp only [w,Pi.single_eq_same]
      · intro j _ hj
        have hw : w j=0 := by simp [w,hj]
        rw [hw,zero_smul]
      · exact fun hn↦False.elim (hn (Finset.mem_univ _))
    exact congrArg Subtype.val h
  refine ⟨Y,T,χ',hMark',hYZ,hYi,hRT.symm ▸ hCompl,LinearMap.ker_eq_bot.mp hKer,?_,hAxis,?_⟩
  · intro a x
    let g := L.fullPhase.symm (fun k↦a (e.symm k))
    let d : E→L[ℝ]E := mfderiv Iₘ Iₘ (ψ.action g.val) p
    have hg : g.val=actualMarkedActiveDiskMonomial B a := hF a
    have hG (i:I') : L.fullPhase g (e i)=a i := by simp [g]
    let Q' : ↥(ψ.stabilizer p)→*(W≃ₗ[ℝ]W) :=
      {toFun:=fun h↦(Q h).toLinearEquiv
       map_one':=by rw [map_one Q]; rfl
       map_mul':=fun h j↦by rw [map_mul Q]; rfl}
    have hLine := actualWeightLineAction_scalar L P Q' b hb
    have hTw : Q g (Ψ x.2)=Ψ (actualStockComplexRotation a x.2) := by
      calc
        Q g (Ψ x.2)=∑ i:I',Q g (x.2 i • b (e i)) := by rw [hSum,map_sum]
        _=∑ i:I',((a i:ℂ)*x.2 i) • b (e i) := by
          apply Finset.sum_congr rfl
          intro i _
          have h := hLine (e i) g (x.2 i)
          change Q g (x.2 i • b (e i))=(L.fullPhase g (e i):ℂ) • (x.2 i • b (e i)) at h
          rw [hG,smul_smul] at h
          exact h
        _=Ψ (actualStockComplexRotation a x.2) := by rw [hSum]; rfl
    have hYfix : d x.1.val=x.1.val := hFix g x.1.val (hYZ x.1.property)
    have hWfix : d (Ψ x.2).val=(Ψ (actualStockComplexRotation a x.2)).val :=
      (hQ g (Ψ x.2)).symm.trans (congrArg Subtype.val hTw)
    have hEq : d (T x)=T (actualStockTransverseRotation Y a x) := by
      rw [hT x,map_add,hYfix,hWfix]
      rfl
    exact hg ▸ hEq.symm
  · intro i
    rw [hAxis,hAxis,one_smul,nativeJComplex_I_smul]
    change 0<(Ωp.restrict W) (b (e i)) (P.J (b (e i)))
    rw [←hP]
    exact P.compatible_positive (b (e i)) (b.ne_zero (e i))

#print axioms exists_actualOriginalBookTransverseLinearFrame
end CannasHarness.Chapter28ActualOriginalBookTransverseLinearFrame
