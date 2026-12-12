import CannasHarness.Chapter28ActualNativePatchWindow
import CannasHarness.Chapter28ActualNativeMixedSeamRelativePhase
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualNativeMixedSeamConjugate
open CannasHarness.Chapter28ActualNativePatchWindow
open CannasHarness.Chapter28ActualNativeMixedSeamRelativePhase
open CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates
open CannasHarness.Chapter28FiniteComplexRealSlice
open CannasHarness.Chapter28FiniteComplexBoundaryPhase
open CannasHarness.Chapter28FiniteSquaredRadiusBox
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I J K E M : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction (K→Circle) M]

local notation "G₀" => StockMixedGroup I J
local notation "S₀" => StockMixedCell I J
local notation "P₀" => ComplexRadiusProduct I (J→ℝ)
local notation "D₀" => RadiusProduct I (J→ℝ)
local notation "V" => (K→ℝ)
local notation "T" => (K→Circle)
local notation "Iᴹ" => (𝓘(ℝ,CircleProductModel J).prod 𝓘(ℝ,P₀))
local notation "Iᴺ" => 𝓘(ℝ,E)
local instance stockAtlas : ChartedSpace (CircleProductModel J) (J→Circle) :=
  standardCircleProductChartedSpace J

/-- The actual model-open preimage of the original moment window in
the true mixed chart; all atlas instances are inherited. -/
def actualNativeMixedSeamChartWindow
    {W : Opens S₀} {Y : Opens M} (e : Diffeomorph Iᴹ Iᴺ W Y ∞)
    (ν : M→V) (hν : Continuous ν) (O : Set V) (hO : IsOpen O) : Opens S₀ :=
  actualPatchWindow e ⟨ν ⁻¹' O,hO.preimage hν⟩

/-- Original native seam conjugated to its actual mixed chart on a
saturated open moment window. The smoothness and equivariance of the
conjugate follow here, not an extra mixed-model input. Outside the
chart restriction totalize by identity with no regularity claim. -/
theorem exists_actualNativeMixedSeamConjugate
    {W : Opens S₀} {Y : Opens M} (e : Diffeomorph Iᴹ Iᴺ W Y ∞)
    (ν : M→V) (hν : Continuous ν) (O : Set V) (hO : IsOpen O)
    (hY : ν ⁻¹' O⊆Y) (f : M→M)
    (hf : ContMDiffOn Iᴺ Iᴺ ∞ f (ν ⁻¹' O))
    (hMom : ∀y,ν y∈O→ν (f y)=ν y)
    (hInv : ∀ a : T,∀y,ν (a•y)=ν y)
    (hEquiv : ∀a : T,∀y,ν y∈O→f (a•y)=a•f y)
    (mark : G₀→T)
    (hRotate : ∀(a : G₀)(p : W),stockMixedAct a p.val∈W)
    (hMark : ∀(a : G₀)(p : W),
      (e ⟨stockMixedAct a p.val,hRotate a p⟩:M)=mark a•(e p:M))
    (A : V→L[ℝ]D₀) (c : D₀)
    (hCoord : ∀p : W,finiteComplexSquaredRadius p.val.2=A (ν (e p))+c) :
    let U := actualNativeMixedSeamChartWindow e ν hν O hO
    let u : U→W := Opens.inclusion (actualPatchWindow_le e ⟨ν ⁻¹' O,hO.preimage hν⟩)
    ∃ F : S₀→S₀,ContMDiffOn Iᴹ Iᴹ ∞ F U ∧
      (∀p : U,F p.val∈U) ∧
      (∀p : U,actualMixedMoment (F p.val)=actualMixedMoment p.val) ∧
      (∀(p : U)(a : G₀),F (stockMixedAct a p.val)=stockMixedAct a (F p.val)) ∧
      (∀(p : U)(hp : F p.val∈W),(e ⟨F p.val,hp⟩:M)=f (e (u p))) := by
  classical
  dsimp only
  let YO : Opens M := ⟨ν ⁻¹' O,hO.preimage hν⟩
  let U := actualNativeMixedSeamChartWindow e ν hν O hO
  let u : U→W := Opens.inclusion (actualPatchWindow_le e YO)
  let ee : Diffeomorph Iᴹ Iᴺ U (Y⊓YO : Opens M) ∞ :=
    actualPatchWindowDiffeomorph e YO
  let ff : (Y⊓YO : Opens M)→(Y⊓YO : Opens M) := fun y↦
    ⟨f y.val,hY (by change ν (f y.val)∈O; rw [hMom y.val y.property.2];exact y.property.2),
      by change ν (f y.val)∈O; rw [hMom y.val y.property.2];exact y.property.2⟩
  have hff : ContMDiff Iᴺ Iᴺ ∞ ff := by
    apply (ContMDiff.subtypeVal_comp_iff (Y⊓YO) ff).mp
    intro y
    have hy : y.val∈ν ⁻¹' O := y.property.2
    exact ((hf y.val hy).contMDiffAt ((hO.preimage hν).mem_nhds hy)).comp y
      contMDiff_subtype_val.contMDiffAt
  let k : U→U := ee.symm ∘ ff ∘ ee
  have hk : ContMDiff Iᴹ Iᴹ ∞ k := ee.symm.contMDiff.comp (hff.comp ee.contMDiff)
  have hee (x : U) : (ee x:M)=(e (u x):M) := rfl
  have hkEq (x : U) : (ee (k x):M)=f (ee x:M) := by
    change (ee (ee.symm (ff (ee x))):M) = f (ee x:M)
    rw [ee.apply_symm_apply]
  let F : S₀→S₀ := fun x↦if hx : x∈U then (k ⟨x,hx⟩).val else x
  have hF (p : U) : F p.val=(k p).val := dif_pos p.property
  have hRotU (a : G₀) (p : U) : stockMixedAct a p.val∈U := by
    let pa : W := ⟨stockMixedAct a p.val,hRotate a (u p)⟩
    apply (actualPatchWindow_mem_iff e YO pa).mpr
    change ν (e pa)∈O
    rw [hMark a (u p),hInv,←hee p]
    exact (ee p).property.2
  have hRot (a : G₀) (p : U) :
      (ee ⟨stockMixedAct a p.val,hRotU a p⟩:M)=mark a•(ee p:M) :=
    hMark a (u p)
  refine ⟨F,?_,fun p↦(hF p).symm ▸ (k p).property,?_,?_,?_⟩
  · intro p hp
    let x : U := ⟨p,hp⟩
    apply ((contMDiffAt_subtype_iff (x:=x)).mp ?_).contMDiffWithinAt
    have hK : ContMDiff Iᴹ Iᴹ ∞ (fun a : U↦(k a).val) := contMDiff_subtype_val.comp hk
    have hF' : F ∘ (Subtype.val : U→S₀) = fun a : U↦(k a).val := funext hF
    change ContMDiffAt Iᴹ Iᴹ ∞ (F ∘ (Subtype.val : U→S₀)) x
    rw [hF']
    exact hK.contMDiffAt
  · intro p
    have hh : finiteComplexSquaredRadius (F p.val).2=finiteComplexSquaredRadius p.val.2 := by
      rw [hF p]
      calc
        finiteComplexSquaredRadius (k p).val.2=A (ν (e (u (k p))))+c := hCoord (u (k p))
        _=A (ν (e (u p)))+c := by
          rw [←hee (k p),←hee p,hkEq,hMom (ee p).val (ee p).property.2]
        _=finiteComplexSquaredRadius p.val.2 := (hCoord (u p)).symm
    apply Prod.ext
    · change (F p.val).2.1=p.val.2.1
      exact congrArg (fun z : D₀↦z.1) hh
    · funext i
      apply Subtype.ext
      exact congrArg (fun z : D₀↦z.2 i) hh
  · intro p a
    let pa : U := ⟨stockMixedAct a p.val,hRotU a p⟩
    let ka : U := ⟨stockMixedAct a (k p).val,hRotU a (k p)⟩
    have he : k pa=ka := by
      apply ee.injective
      apply Subtype.ext
      change (ee (k pa):M)=(ee ka:M)
      rw [hkEq pa,hRot a p,hRot a (k p),hkEq p]
      exact hEquiv (mark a) (ee p).val (ee p).property.2
    change F pa.val=stockMixedAct a (F p.val)
    exact (hF pa).trans ((congrArg Subtype.val he).trans
      (congrArg (stockMixedAct a) (hF p).symm))
  · intro p hp
    have hEq : (⟨F p.val,hp⟩:W)=u (k p) := Subtype.ext (hF p)
    rw [hEq,←hee (k p),hkEq p,hee p]

end CannasHarness.Chapter28ActualNativeMixedSeamConjugate
