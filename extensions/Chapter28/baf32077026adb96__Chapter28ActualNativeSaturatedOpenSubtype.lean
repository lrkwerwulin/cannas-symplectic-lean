import CannasHarness.CodexAIGCChapter01Manifold
import Mathlib.Geometry.Manifold.LocalDiffeomorph

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualNativeSaturatedOpenSubtype
open CannasHarness.Smooth

variable {E F M N:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

/-- Convert the actual native partial comparison to a genuine
diffeomorphism between its literal open subtypes, without copying
or changing their charts. The forward and inverse values are the
same as the actual original ambient comparison. -/
def actualNativePartialDiffeo_betweenOpens
    (C:PartialDiffeomorph IE IF M N ∞) (U:Opens M) (V:Opens N)
    (hU:C.source=(U:Set M)) (hV:C.target=(V:Set N)) :
    Diffeomorph IE IF U V ∞ := by
  let f : U→V := fun p↦⟨C p,by
    change C p∈(V:Set N)
    rw [←hV]
    exact C.map_source (hU.symm ▸ p.property)⟩
  let g : V→U := fun q↦⟨C.symm q,by
    change C.symm q∈(U:Set M)
    rw [←hU]
    have hq : (q:N)∈C.target := hV.symm ▸ q.property
    exact C.symm.map_source hq⟩
  have hf : ContMDiff IE IF ∞ f := by
    apply (ContMDiff.subtypeVal_comp_iff V f).mp
    change ContMDiff IE IF ∞ ((C:M→N) ∘ (Subtype.val:U→M))
    exact C.contMDiffOn_toFun.comp_contMDiff contMDiff_subtype_val
      (fun p↦hU.symm ▸ p.property)
  have hg : ContMDiff IF IE ∞ g := by
    apply (ContMDiff.subtypeVal_comp_iff U g).mp
    change ContMDiff IF IE ∞ ((C.symm:N→M) ∘ (Subtype.val:V→N))
    exact C.contMDiffOn_invFun.comp_contMDiff contMDiff_subtype_val
      (fun q↦hV.symm ▸ q.property)
  refine ⟨⟨f,g,?_,?_⟩,hf,hg⟩
  · intro p
    apply Subtype.ext
    exact C.left_inv (hU.symm ▸ p.property)
  · intro q
    apply Subtype.ext
    exact C.right_inv (hV.symm ▸ q.property)

theorem actualNativePartialDiffeo_betweenOpens_apply
    (C:PartialDiffeomorph IE IF M N ∞) (U:Opens M) (V:Opens N)
    (hU:C.source=(U:Set M)) (hV:C.target=(V:Set N)) (p:U) :
    ((actualNativePartialDiffeo_betweenOpens C U V hU hV) p:N)=C p :=
  rfl

theorem actualNativePartialDiffeo_betweenOpens_symm_apply
    (C:PartialDiffeomorph IE IF M N ∞) (U:Opens M) (V:Opens N)
    (hU:C.source=(U:Set M)) (hV:C.target=(V:Set N)) (p:V) :
    ((actualNativePartialDiffeo_betweenOpens C U V hU hV).symm p:M)=C.symm p :=
  rfl

/-- Exact full pullback identity on the actual open subtype:
the same ambient forms are compared after the actual inclusion.
This is the native local tensor statement required by moment-cover
gluing rather than a merely ambient equality on points. -/
theorem actualNativePartialDiffeo_betweenOpens_pullback
    (C:PartialDiffeomorph IE IF M N ∞) (U:Opens M) (V:Opens N)
    (hU:C.source=(U:Set M)) (hV:C.target=(V:Set N))
    (A:Form E M 2) (B:Form F N 2)
    (hΩ:∀p∈C.source,Form.pullback (E:=E) (F:=F) (C:M→N) B p=A p) :
    let e := actualNativePartialDiffeo_betweenOpens C U V hU hV
    Form.pullback (E:=E) (F:=F) (fun p:U↦(e p:N)) B =
      Form.pullback (E:=E) (F:=E) (Subtype.val:U→M) A := by
  dsimp only
  funext p
  let j : U→M := Subtype.val
  have hP : j p∈C.source := hU.symm ▸ p.property
  have hj : MDifferentiableAt IE IE j p :=
    (contMDiff_subtype_val (I:=IE) (n:=∞)).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt IE IF (C:M→N) (j p) := C.mdifferentiableAt (by simp) hP
  have he := mfderiv_comp p hc hj
  change (B (C (j p))).compContinuousLinearMap (mfderiv IE IF ((C:M→N)∘j) p)=
    (A (j p)).compContinuousLinearMap (mfderiv IE IE j p)
  rw [he]
  exact congrArg (fun b:E [⋀^Fin 2]→L[ℝ]ℝ↦b.compContinuousLinearMap (mfderiv IE IE j p)) (hΩ _ hP)

/-- Apply the conversion on the literal preimages of one common
open moment window, supplying both smooth inverses, equality of
moments, and exact original pullback on the open subtypes. -/
theorem exists_actualNativeSaturatedSubtypes {S:Type} [TopologicalSpace S]
    (μ:M→S) (ν:N→S) (hμ:Continuous μ) (hν:Continuous ν) (O:Set S) (hO:IsOpen O)
    (C:PartialDiffeomorph IE IF M N ∞) (hS:C.source=μ ⁻¹' O) (hT:C.target=ν ⁻¹' O)
    (A:Form E M 2) (B:Form F N 2)
    (hEq:∀p∈C.source,ν (C p)=μ p)
    (hΩ:∀p∈C.source,Form.pullback (E:=E) (F:=F) (C:M→N) B p=A p) :
    let U : Opens M := ⟨μ ⁻¹' O,hO.preimage hμ⟩
    let V : Opens N := ⟨ν ⁻¹' O,hO.preimage hν⟩
    ∃ e:Diffeomorph IE IF U V ∞,
      (∀p:U,(e p:N)=C p) ∧ (∀q:V,(e.symm q:M)=C.symm q) ∧
      (∀p:U,ν (e p)=μ p) ∧
      Form.pullback (E:=E) (F:=F) (fun p:U↦(e p:N)) B =
        Form.pullback (E:=E) (F:=E) (Subtype.val:U→M) A := by
  let U : Opens M := ⟨μ ⁻¹' O,hO.preimage hμ⟩
  let V : Opens N := ⟨ν ⁻¹' O,hO.preimage hν⟩
  let e := actualNativePartialDiffeo_betweenOpens C U V hS hT
  refine ⟨e,(fun _↦rfl),(fun _↦rfl),?_,?_⟩
  · intro p
    exact hEq p (hS.symm ▸ p.property)
  · exact actualNativePartialDiffeo_betweenOpens_pullback C U V hS hT A B hΩ

#print axioms actualNativePartialDiffeo_betweenOpens
#print axioms actualNativePartialDiffeo_betweenOpens_pullback
#print axioms exists_actualNativeSaturatedSubtypes
end CannasHarness.Chapter28ActualNativeSaturatedOpenSubtype
