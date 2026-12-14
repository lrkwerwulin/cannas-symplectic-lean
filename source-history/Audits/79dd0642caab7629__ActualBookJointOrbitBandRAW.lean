import CannasHarness.Chapter30ActualPhysicalOrbitBandFibres
import CannasHarness.Chapter30ActualProperFreeRegularCommonBand
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1550000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function
open scoped Manifold

namespace LiteralOrbitBand

private abbrev G := BookRadianTorus Bool
private abbrev M := G × ℝ × ℝ

@[implicit_reducible]
private def originalAction : MulAction G M where
  smul g z := (g*z.1,z.2)
  one_smul z := by
    change (1*z.1,z.2) = z
    rw [one_mul]
  mul_smul g h z := by
    change (g*h*z.1,z.2) = (g*(h*z.1),z.2)
    rw [mul_assoc]

local instance : MulAction G M := originalAction
local instance : ContinuousConstSMul G M where
  continuous_const_smul _ := (continuous_const.mul continuous_fst).prodMk continuous_snd

/-- The original moment coordinate is translated relative to its
nonzero reference level in these actual supplied test coordinates. -/
private def μ (x : M) : ℝ := x.2.2
private theorem invμ (g : G) (x : M) : μ (g • x) = μ x := rfl
private abbrev L := bookMomentLevelAction μ invμ 1
private abbrev U := bookMomentBandAction μ invμ 1 2
private abbrev B := BookMomentBall ℝ 2

private theorem f_mem (p : L × B) : (p.1.val.1,(p.1.val.2.1,1+(p.2:ℝ))) ∈ U := by
  change 1+(p.2:ℝ) ∈ Metric.ball (1:ℝ) 2
  simpa only [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,sub_zero] using p.2.property

private theorem g_mem (p : U) : μ p.val-1 ∈ Metric.ball (0:ℝ) 2 := by
  have hp : μ p.val ∈ Metric.ball (1:ℝ) 2 := p.property
  simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hp

private def f (p : L × B) : U :=
  ⟨(p.1.val.1,(p.1.val.2.1,1+(p.2:ℝ))),f_mem p⟩
private def g (p : U) : L × B :=
  (⟨(p.val.1,(p.val.2.1,1)),rfl⟩,⟨μ p.val-1,g_mem p⟩)

private def physical : L × B ≃ₜ U where
  toFun := f
  invFun := g
  left_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      exact Prod.ext rfl (Prod.ext rfl p.1.property.symm)
    · apply Subtype.ext
      exact add_sub_cancel_left (1:ℝ) (p.2:ℝ)
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext rfl (by change (1:ℝ)+(μ p.val-1) = μ p.val; abel))
  continuous_toFun := by
    have hA : Continuous (fun p : L × B => p.1.val) := continuous_subtype_val.comp continuous_fst
    have hB : Continuous (fun p : L × B => (p.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
    exact (hA.fst.prodMk (hA.snd.fst.prodMk (continuous_const.add hB))).subtype_mk f_mem
  continuous_invFun := by
    have hA : Continuous (fun p : U => p.val) := continuous_subtype_val
    have hF : Continuous (fun p : U => (⟨(p.val.1,p.val.2.1,1),rfl⟩ : L)) :=
      (hA.fst.prodMk (hA.snd.fst.prodMk continuous_const)).subtype_mk (fun _ => rfl)
    have hB : Continuous (fun p : U => (⟨μ p.val-1,g_mem p⟩ : B)) :=
      (hA.snd.snd.sub continuous_const).subtype_mk g_mem
    exact hF.prodMk hB

private def P : BookActualMomentBandHomeo μ invμ (1:ℝ) 2 where
  positive_radius := by norm_num
  physical := physical
  clock _ _ := rfl
  equivariant _ _ _ := rfl

private def t : B := ⟨1/2,by norm_num [Metric.mem_ball,Real.dist_eq]⟩
private def z (x : ℝ) : L := ⟨(1,(x,1)),rfl⟩
private abbrev q (x : ℝ) := bookBandOrbitClass G (P.physical (z x,t))

/-- The same actual orbit representative is retained by the joint
quotient coordinates and by the actual fixed-level inclusion map. -/
theorem audit_actual_orbit_band_joint_clock_and_own_fibre :
    bookActualMomentBandOrbitProduct P (q 0) = (bookBandOrbitClass G (z 0),t) ∧
      bookPhysicalBandOrbitMoment (q 0) = (3/2:ℝ) ∧
    (bookActualBandLayerQuotientFibreHomeo P t
      (bookBandOrbitClass G (bookActualBandLayerHomeo P t (z 0)))).val = q 0 := by
  refine ⟨book_actual_moment_band_product_repr P _ _,?_,?_⟩
  · change (1:ℝ)+1/2 = 3/2
    norm_num
  · rw [book_actual_band_layer_quotient_fibre_inclusion]
    rfl

/-- Same physical moment value does not identify two distinct
horizontal orbit classes in the true joint quotient. -/
theorem audit_actual_orbit_band_distinct_classes_same_moment :
    bookPhysicalBandOrbitMoment (q 0) = bookPhysicalBandOrbitMoment (q 1) ∧
      q 0 ≠ q 1 := by
  refine ⟨rfl,?_⟩
  intro h
  obtain ⟨g,hg⟩ := (book_band_orbit_class_eq_iff G _ _).mp h
  have h₁ := congrArg (fun x : U => x.val.2.1) hg
  change (1:ℝ) = 0 at h₁
  norm_num at h₁

end LiteralOrbitBand

namespace LiteralCommonBuffer

private abbrev G₀ := BookRadianTorus Empty
@[implicit_reducible]
private def trivialAction : MulAction G₀ ℝ where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

local instance : MulAction G₀ ℝ := trivialAction
local instance : ContinuousSMul G₀ ℝ := ⟨continuous_snd⟩

/-- The same true proper identity map and native regular derivative
appear in the free regular common buffer. -/
theorem audit_actual_same_proper_free_regular_buffer :
    ∃ r > 0, IsCompact ((id : ℝ → ℝ) ⁻¹' Metric.closedBall 0 (2*r)) ∧
      ∀ x ∈ (id : ℝ → ℝ) ⁻¹' Metric.closedBall 0 (2*r),
        Surjective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (id : ℝ → ℝ) x) ∧
          ∀ g : G₀, g • x = x → g = 1 := by
  have hReg (x : ℝ) :
      Surjective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (id : ℝ → ℝ) x) := by
    have hh : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (id : ℝ → ℝ) x = ContinuousLinearMap.id ℝ ℝ :=
      ((hasFDerivAt_id (𝕜:=ℝ) x).hasMFDerivAt).mfderiv
    rw [hh]
    exact surjective_id
  obtain ⟨r,hr,hK,_,_,hAll⟩ := actual_book_original_proper_free_regular_common_band (I:=Empty) (E:=ℝ)
    (id : ℝ → ℝ) (Homeomorph.refl ℝ).isProperMap (fun _ _ => rfl) (c:=0)
    (fun _ _ _ _ => funext (fun i : Empty => i.elim)) ⟨1,by norm_num,fun p _ => hReg p⟩
  exact ⟨r,hr,hK,hAll⟩

end LiteralCommonBuffer
#print axioms book_band_orbit_class_isOpenMap
#print axioms book_orbit_band_readout_fibres
#print axioms bookOrbitBandProductHomeomorph
#print axioms book_actual_moment_band_product_clock
#print axioms book_actual_moment_band_product_fibre_iff
#print axioms bookActualBandLayerQuotientFibreHomeo
#print axioms book_actual_band_layer_quotient_fibre_inclusion
#print axioms actual_book_original_proper_free_regular_common_band
#print axioms LiteralOrbitBand.audit_actual_orbit_band_joint_clock_and_own_fibre
#print axioms LiteralOrbitBand.audit_actual_orbit_band_distinct_classes_same_moment
#print axioms LiteralCommonBuffer.audit_actual_same_proper_free_regular_buffer
end Cannas.ActualBookNearbyFree
