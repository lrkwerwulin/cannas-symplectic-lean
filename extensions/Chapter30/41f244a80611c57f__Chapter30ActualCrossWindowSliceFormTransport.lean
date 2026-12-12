import CannasHarness.Chapter30ActualCrossWindowLiteralPhaseLift

/-! Same original ambient form, two genuinely different phase
windows. The changing phase cancels by the true product-level
pullback identity (not by treating a varying phase as a constant
symplectic translation). The actual full point stabilizer stays
unchanged, including any ineffective subgroup. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCrossWindow
open Ch30FiniteCoverVolume

variable {G D E M K₁ K₂ L₁ L₂ : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup K₁] [NormedSpace ℝ K₁] [TopologicalSpace L₁] [ChartedSpace K₁ L₁]
  [NormedAddCommGroup K₂] [NormedSpace ℝ K₂] [TopologicalSpace L₂] [ChartedSpace K₂ L₂]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "IK₁" => 𝓘(ℝ,K₁)
local notation "IK₂" => 𝓘(ℝ,K₂)
local notation "IT₂" => 𝓘(ℝ,D×K₂)
variable {ψ : SmoothAction D G E M} {a₁ : L₁→M} {a₂ : L₂→M}
  {g : G} {u : L₁} {v : L₂}
  (A : ActualCrossWindowPhaseLift (K₁:=K₁) (K₂:=K₂) ψ a₁ a₂ g u v)

theorem actual_cross_window_lift_anchor_orbit (z : A.domain) :
    a₂ (A.lift z)=ψ.action ((A.phase z)⁻¹*g) (a₁ z.val) := by
  calc
    a₂ (A.lift z)=ψ.action (A.phase z)⁻¹ (ψ.action (A.phase z) (a₂ (A.lift z))) := by
      rw [←ψ.mul,inv_mul_cancel,ψ.one]
    _= ψ.action (A.phase z)⁻¹ (ψ.action g (a₁ z.val)) :=
      congrArg (ψ.action (A.phase z)⁻¹) (A.original_anchor z)
    _= ψ.action ((A.phase z)⁻¹*g) (a₁ z.val) := (ψ.mul _ _ _).symm

theorem actual_cross_window_lift_full_stabilizer (z : A.domain) :
    ψ.stabilizer (a₂ (A.lift z))=ψ.stabilizer (a₁ z.val) := by
  rw [actual_cross_window_lift_anchor_orbit A z]
  let b := (A.phase z)⁻¹*g
  have hi : Injective (ψ.action b) := (show LeftInverse (ψ.action b⁻¹) (ψ.action b) from
    fun x=>by rw [←ψ.mul,inv_mul_cancel,ψ.one]).injective
  ext a
  change ψ.action a (ψ.action b (a₁ z.val))=ψ.action b (a₁ z.val) ↔
    ψ.action a (a₁ z.val)=a₁ z.val
  rw [←ψ.mul,mul_comm a b,ψ.mul]
  exact hi.eq_iff

section Forms
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
  {w : SymplecticForm E M}

/-- Equality of the original two induced slice forms on the entire
actual open branch. No triviality or effectivity was assumed. -/
theorem actual_cross_window_lift_signed_form
    (hω : ψ.IsSymplectic w) (ha₁ : ContMDiff IK₁ IE ∞ a₁)
    (h₂ : letI : ChartedSpace (D×K₂) (G×L₂) := prodChartedSpace D G K₂ L₂
      let b : G×L₂→M := fun t=>ψ.action t.1 (a₂ t.2)
      ContMDiff IT₂ IE ∞ b ∧
        Form.pullback (E:=D×K₂) b w.form =
          Form.pullback (E:=D×K₂) (Prod.snd : G×L₂→L₂) (Form.pullback (E:=K₂) a₂ w.form)) :
    Form.pullback (E:=K₁) A.lift (Form.pullback (E:=K₂) a₂ w.form) =
      Form.pullback (E:=K₁) (Subtype.val : A.domain→L₁) (Form.pullback (E:=K₁) a₁ w.form) := by
  letI : ChartedSpace (D×K₂) (G×L₂) := prodChartedSpace D G K₂ L₂
  let i : A.domain→L₁ := Subtype.val
  let j : A.domain→G×L₂ := fun x=>(A.phase x,A.lift x)
  let s : G×L₂→L₂ := Prod.snd
  let b : G×L₂→M := fun t=>ψ.action t.1 (a₂ t.2)
  let T : M→M := ψ.action g
  have hi : ContMDiff IK₁ IK₁ ∞ i := contMDiff_subtype_val
  have hj : ContMDiff IK₁ IT₂ ∞ j := by
    rw [modelWithCornersSelf_prod]
    exact A.phase_smooth.prodMk A.lift_smooth
  have hs : ContMDiff IT₂ IK₂ ∞ s := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_snd
  have hT : ContMDiff IE IE ∞ T := ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hA : b∘j=T∘(a₁∘i) := funext A.original_anchor
  let β₁ := Form.pullback (E:=K₁) a₁ w.form
  let β₂ := Form.pullback (E:=K₂) a₂ w.form
  calc
    Form.pullback (E:=K₁) A.lift β₂ =
        Form.pullback (E:=K₁) j (Form.pullback (E:=D×K₂) s β₂) :=
      actual_native_cover_form_pullback_comp j s hj hs β₂
    _=Form.pullback (E:=K₁) j (Form.pullback (E:=D×K₂) b w.form) :=
      congrArg (Form.pullback (E:=K₁) j) h₂.2.symm
    _=Form.pullback (E:=K₁) (b∘j) w.form :=
      (actual_native_cover_form_pullback_comp j b hj h₂.1 w.form).symm
    _=Form.pullback (E:=K₁) (T∘(a₁∘i)) w.form := congrArg (fun f=>Form.pullback (E:=K₁) f w.form) hA
    _=Form.pullback (E:=K₁) (a₁∘i) (Form.pullback (E:=E) T w.form) :=
      actual_native_cover_form_pullback_comp (a₁∘i) T (ha₁.comp hi) hT w.form
    _=Form.pullback (E:=K₁) (a₁∘i) w.form := congrArg (Form.pullback (E:=K₁) (a₁∘i)) (hω g)
    _=Form.pullback (E:=K₁) i β₁ :=
      actual_native_cover_form_pullback_comp i a₁ hi ha₁ w.form
end Forms

#print axioms actual_cross_window_lift_anchor_orbit
#print axioms actual_cross_window_lift_full_stabilizer
#print axioms actual_cross_window_lift_signed_form
end CannasHarness.Smooth.Ch30ActualCrossWindow
