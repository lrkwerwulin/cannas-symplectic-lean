import CannasHarness.Chapter30ActualNativeAnchoredBandSection

/-! Restrict an already genuine native product readout to the
literal given source open and first-factor open. We use this for
both sides of the same original physical/quotient saturation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold

variable {E F H X Y Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace F Y]
  [TopologicalSpace Z] [ChartedSpace H Z]
local notation "IX" => 𝓘(ℝ,E)
local notation "IY" => 𝓘(ℝ,F)
local notation "IZ" => 𝓘(ℝ,H)
local notation "IP" => (ModelWithCorners.prod IY IZ)
variable (e : Diffeomorph 𝓘(ℝ,E) ((𝓘(ℝ,F)).prod 𝓘(ℝ,H)) X (Y×Z) ∞) (W : Opens X) (V : Opens Y)
  (hWV : ∀ x : X, x∈W ↔ (e x).1∈V)

/-- Keep both actual coordinates, restricting the first one to
the specified open and retaining the genuine inverse. -/
def bookNativeOpenProductReadoutRestriction :
    Diffeomorph IX IP W (V×Z) ∞ where
  toEquiv := {
    toFun x := (⟨(e x.val).1,(hWV _).mp x.property⟩,(e x.val).2)
    invFun a := ⟨e.symm (a.1.val,a.2),by
      apply (hWV _).mpr
      rw [e.apply_symm_apply]
      exact a.1.property⟩
    left_inv x := Subtype.ext (e.symm_apply_apply x.val)
    right_inv a := by
      have h := e.apply_symm_apply (a.1.val,a.2)
      exact Prod.ext (Subtype.ext (congrArg (Prod.fst : Y×Z → Y) h)) (congrArg (Prod.snd : Y×Z → Z) h) }
  contMDiff_toFun := by
    let f : W→Y×Z := e ∘ Subtype.val
    have hf : ContMDiff IX IP ∞ f := e.contMDiff.comp contMDiff_subtype_val
    let g : W→V := fun x => ⟨(f x).1,(hWV _).mp x.property⟩
    have hg : ContMDiff IX IY ∞ g :=
      (ContMDiff.subtypeVal_comp_iff V g).mp (contMDiff_fst.comp hf)
    exact hg.prodMk (contMDiff_snd.comp hf)
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff W _).mp
    have hg : ContMDiff IP IP ∞ (fun a : V×Z => (a.1.val,a.2)) :=
      (contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd
    exact e.symm.contMDiff.comp hg

theorem book_native_open_product_readout_restriction_exact (x : W) (a : V×Z) :
    let d := bookNativeOpenProductReadoutRestriction e W V hWV
    ((d x).1.val,(d x).2) = e x.val ∧
    (d.symm a).val = e.symm (a.1.val,a.2) :=
  ⟨Prod.eta _,rfl⟩

end Cannas.ActualBookNearbyFree
