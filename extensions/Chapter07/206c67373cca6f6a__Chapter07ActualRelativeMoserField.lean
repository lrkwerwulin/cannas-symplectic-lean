import CannasHarness.Chapter30ActualNativeInversePencilSection

/-! The actual signed inverse contraction for arbitrary relative smooth
families of symplectic forms and covectors on the original manifold.
Use the exact already-verified pointwise inverse and chart transport
with the given tensor as a constant special case of that algebraic API.
The family itself need not be affine and is smooth only on the given
closed time set. No global time extension or flow is asserted. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Function
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch07ActualRelativeMoserField
open Ch30ActualCircleCoupling
variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace F M]
local notation "IF" => 𝓘(ℝ,F)
local notation "A₁" => (F [⋀^Fin 1]→L[ℝ]ℝ)
local notation "A₂" => (F [⋀^Fin 2]→L[ℝ]ℝ)

/-- The exact pointwise field, i_X ω=-η, with no independently
chosen vector field or supplied regularity. -/
def relativeMoserField (w : ℝ→Form F M 2) (η : ℝ→Form F M 1)
    (t : ℝ) (p : M) : TangentSpace IF p :=
  (show A₂ from w t p).curryLeft.inverse (-η t p)

def relativeMoserFieldInChart (w : ℝ→Form F M 2) (η : ℝ→Form F M 1) (p : M)
    (z : ℝ×F) : F :=
  ((w z.1).inChart p z.2).curryLeft.inverse (-(η z.1).inChart p z.2)

private theorem affine_at_zero (A B : Form F M 2) :
    actualNativeCouplingAffine A B (0:ℝ)=A := by
  simp [actualNativeCouplingAffine]

variable [FiniteDimensional ℝ F]

/-- Actual original signed equation, with uniqueness by nondegeneracy. -/
theorem relativeMoserField_contraction_and_unique
    (w : ℝ→Form F M 2) (η : ℝ→Form F M 1) (t : ℝ) (p : M)
    (h : (w t).IsNondegenerate) :
    (∀ v : F,Form.eval₂ (w t) p (relativeMoserField w η t p) v=-Form.eval₁ (η t) p v) ∧
    ∀ u : F,(∀ v : F,Form.eval₂ (w t) p u v=-Form.eval₁ (η t) p v)→u=relativeMoserField w η t p := by
  let A : A₂ := w t p
  let X : F := relativeMoserField w η t p
  have hn : actualNativeLeftNondegenerate A := h p
  have hc (v : F) : Form.eval₂ (w t) p (relativeMoserField w η t p) v=-Form.eval₁ (η t) p v := by
    change A.curryLeft (A.curryLeft.inverse (-η t p)) ![v]=_
    rw [(actual_native_curryLeft_invertible A hn).self_apply_inverse]
    rfl
  refine ⟨hc,?_⟩
  intro u hu
  apply sub_eq_zero.mp
  apply hn
  intro v
  change A.curryLeft (u-X) ![v]=0
  rw [map_sub]
  change Form.eval₂ (w t) p u v-Form.eval₂ (w t) p (relativeMoserField w η t p) v=0
  rw [hu v,hc,sub_self]

variable [IsManifold 𝓘(ℝ,F) ∞ M]

/-- The original actual tangent field is precisely the chart
coefficient after real coordinate tangent change. -/
theorem relativeMoserField_native_chart
    (w : ℝ→Form F M 2) (η : ℝ→Form F M 1) (t : ℝ) (p : M)
    {y : F} (hy : y∈(chartAt F p).target) (h : (w t).IsNondegenerate) :
    let q := (chartAt F p).symm y
    (show F→L[ℝ]F from mfderiv IF IF (chartAt F p) q) (relativeMoserField w η t q)=
      relativeMoserFieldInChart w η p (t,y) := by
  let c := chartAt F p
  let q := c.symm y
  have hq : q∈c.source := c.map_target hy
  have hn : actualNativeLeftNondegenerate (show A₂ from actualNativeCouplingAffine (w t) (w t) 0 q) := by
    rw [affine_at_zero]
    exact h q
  have he := actual_native_signed_pencil_chart_coordinate (w t) (w t) (η t) 0 p q hq hn
  change (show F→L[ℝ]F from mfderiv IF IF c q)
    (actualNativeSignedPencilField (w t) (w t) (η t) 0 q)=
    actualNativeSignedPencilChartField (w t) (w t) (η t) p (0,c q) at he
  rw [c.right_inv hy] at he
  simpa only [actualNativeSignedPencilField,actualNativeSignedPencilChartField,
    relativeMoserField,relativeMoserFieldInChart,affine_at_zero] using he

/-- Actual invertibility of the chart contraction map, obtained by
transporting a vector in a vanishing radical across the true chart. -/
theorem relativeMoserField_chart_invertible (B : Form F M 2) (p : M)
    {y : F} (hy : y∈(chartAt F p).target) (h : B.IsNondegenerate) :
    (B.inChart p y).curryLeft.IsInvertible := by
  apply actual_native_curryLeft_invertible
  let c := chartAt F p
  let L : F≃L[ℝ]F := (mdifferentiable_chart (I:=IF) p).symm.mfderiv hy
  intro u hu
  apply L.injective
  rw [map_zero]
  apply h (c.symm y)
  intro v
  obtain ⟨a,ha⟩ := L.surjective v
  rw [←ha]
  have he := hu a
  change B (c.symm y) (fun j=>L (![u,a] j))=0 at he
  have hArgs : (fun j : Fin 2=>L (![u,a] j))=![L u,L a] := by
    funext j
    fin_cases j <;> rfl
  rwa [hArgs] at he

/-- The actual field has genuine joint smooth chart coefficients on
the exact original time set including its endpoints. -/
theorem relativeMoserField_chart_smooth
    (w : ℝ→Form F M 2) (η : ℝ→Form F M 1) (s : Set ℝ)
    (hw : Form.IsSmoothFamily w s) (hη : Form.IsSmoothFamily η s)
    (hNondeg : ∀ t∈s,(w t).IsNondegenerate) (p : M) :
    ContDiffOn ℝ ∞ (relativeMoserFieldInChart w η p) (s×ˢ(chartAt F p).target) := by
  let C := ContinuousAlternatingMap.curryLeftLI (𝕜:=ℝ) (E:=F) (F:=ℝ) (n:=1)
  let L : ℝ×F→(F→L[ℝ]A₁) := fun z=>((w z.1).inChart p z.2).curryLeft
  let R : ℝ×F→A₁ := fun z=>-(η z.1).inChart p z.2
  let U := s×ˢ(chartAt F p).target
  have hC : ContDiff ℝ ∞ C :=
    LinearIsometry.contDiff (𝕜:=ℝ) (n:=∞) (E:=A₂) (F:=F→L[ℝ]A₁) C
  have hL : ContDiffOn ℝ ∞ L U := hC.comp_contDiffOn (hw p)
  have hR : ContDiffOn ℝ ∞ R U := (hη p).neg
  intro z hz
  have hi := relativeMoserField_chart_invertible (w z.1) p hz.2 (hNondeg z.1 hz.1)
  have hInvAt : ContDiffAt ℝ ∞ (fun a : F→L[ℝ]A₁=>a.inverse) (L z) :=
    (show (L z).IsInvertible from hi).contDiffAt_map_inverse
  have hI := hInvAt.comp_contDiffWithinAt z (hL z hz)
  exact hI.clm_apply (hR z hz)

#print axioms relativeMoserField_contraction_and_unique
#print axioms relativeMoserField_native_chart
#print axioms relativeMoserField_chart_invertible
#print axioms relativeMoserField_chart_smooth
end CannasHarness.Smooth.Ch07ActualRelativeMoserField
