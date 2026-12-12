import CannasHarness.Chapter30ActualNativeJointBandQuotient
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The genuinely jointly smooth comparison on the shared open
clock gives a true smooth whole-real-time isotopy to any fixed
clock endpoint. Flat retiming stays in the common band even
outside [0,1], with the intended physical time at s=1. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
noncomputable section
open Set Filter Function Topology TopologicalSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Clock" => BookNativeMomentClock

def bookNativeIsotopyClock {c : ℝ} (t : Clock c) (s : ℝ) : Clock c :=
  ⟨(t:ℝ)*Real.smoothTransition s,abs_lt.mp (calc
    |(t:ℝ)*Real.smoothTransition s| = |(t:ℝ)| * Real.smoothTransition s := by
      rw [abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg s)]
    _ ≤ |(t:ℝ)| := mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one s)
    _ < c := abs_lt.mpr t.2)⟩

theorem book_native_isotopy_clock_smooth {c : ℝ} (t : Clock c) :
    ContMDiff IR IR ∞ (bookNativeIsotopyClock t) := by
  apply (ContMDiff.subtypeVal_comp_iff (Clock c) _).mp
  exact (contDiff_const.mul (Real.smoothTransition.contDiff (n:=⊤))).contMDiff

theorem book_native_isotopy_clock_zero {c : ℝ} (hc : 0<c) (t : Clock c) :
    bookNativeIsotopyClock t 0=bookNativeBandZero c hc :=
  Subtype.ext (by change (t:ℝ)*Real.smoothTransition 0=0; rw [Real.smoothTransition.zero,mul_zero])

theorem book_native_isotopy_clock_one {c : ℝ} (t : Clock c) :
    bookNativeIsotopyClock t 1=t :=
  Subtype.ext (by change (t:ℝ)*Real.smoothTransition 1=(t:ℝ); rw [Real.smoothTransition.one,mul_one])

variable {H B : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace B] [ChartedSpace H B] {c : ℝ} {hc : 0<c}
local notation "IB" => 𝓘(ℝ,H)

/-- The diffeomorphisms along the isotopy are the actual descended
ones, rather than a chosen weak homotopy of the end maps. -/
def BookNativeBandQuotientFamily.isotopy
    (Q : BookNativeBandQuotientFamily (H:=H) B c hc) (t : Clock c) : Isotopy H B where
  atTime s := Q.atClock (bookNativeIsotopyClock t s)
  starts b := by rw [book_native_isotopy_clock_zero hc]; exact Q.starts b
  smooth := Q.smooth.comp (contMDiff_fst.prodMk ((book_native_isotopy_clock_smooth t).comp contMDiff_snd))

theorem BookNativeBandQuotientFamily.isotopy_end
    (Q : BookNativeBandQuotientFamily (H:=H) B c hc) (t : Clock c) :
    (Q.isotopy t).atTime 1=Q.atClock t :=
  congrArg Q.atClock (book_native_isotopy_clock_one t)

theorem BookNativeBandQuotientFamily.isotopy_inverse_smooth
    (Q : BookNativeBandQuotientFamily (H:=H) B c hc) (t : Clock c) :
    ContMDiff (ModelWithCorners.prod IB IR) IB ∞
      (fun p : B×ℝ => ((Q.isotopy t).atTime p.2).symm p.1) :=
  Q.inverseSmooth.comp (contMDiff_fst.prodMk ((book_native_isotopy_clock_smooth t).comp contMDiff_snd))

#print axioms bookNativeIsotopyClock
#print axioms book_native_isotopy_clock_smooth
#print axioms BookNativeBandQuotientFamily.isotopy
#print axioms BookNativeBandQuotientFamily.isotopy_end
#print axioms BookNativeBandQuotientFamily.isotopy_inverse_smooth
end CannasHarness.Smooth.Ch30NativeChern
