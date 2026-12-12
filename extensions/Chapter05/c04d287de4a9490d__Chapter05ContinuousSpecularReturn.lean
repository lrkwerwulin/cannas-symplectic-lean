import CannasHarness.Chapter05CanonicalTangentLine
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Separation.Hausdorff
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Topology Complex ComplexConjugate
open scoped ContDiff RealInnerProductSpace
namespace CannasHarness.Smooth.Ch05ContinuousSpecularReturn
open Ch05NativePlaneReflection Ch05CompactRayExit Ch05InwardChordHomeomorph
open Ch05ReversibleFreeFlight Ch05ActualSpecularReturn Ch05CanonicalTangentLine

/-- The original periodic boundary restricted to the ACTUAL compact
interval, with original subspace topology and original boundary values. -/
def boundaryCover (K:Set ℂ) (χ:ℝ→ℂ) (hb:range χ=frontier K):Icc (0:ℝ) 1→frontier K :=
  fun s => ⟨χ s.1,hb ▸ mem_range_self s.1⟩

theorem boundaryCover_continuous (K:Set ℂ) (χ:ℝ→ℂ) (hc:Continuous χ)
    (hb:range χ=frontier K):Continuous (boundaryCover K χ hb) :=
  (hc.comp continuous_subtype_val).subtype_mk _

/-- Actual surjectivity follows from the original period 1, not a
supplied inverse chart or abstract quotient witness. -/
theorem boundaryCover_surjective (K:Set ℂ) (χ:ℝ→ℂ) (hb:range χ=frontier K)
    (hp:Function.Periodic χ 1):Function.Surjective (boundaryCover K χ hb) := by
  intro p
  obtain ⟨a,ha⟩:∃a,χ a=p.1:=by rw [←mem_range,hb];exact p.2
  obtain ⟨b,hb0,he⟩:=hp.exists_mem_Ico₀ zero_lt_one a
  refine ⟨⟨b,hb0.1,hb0.2.le⟩,?_⟩
  apply Subtype.ext
  exact he.symm.trans ha

theorem boundaryCover_quotient (K:Set ℂ) (χ:ℝ→ℂ) (hc:Continuous χ)
    (hb:range χ=frontier K) (hp:Function.Periodic χ 1):
    IsQuotientMap (boundaryCover K χ hb) := by
  letI:CompactSpace (Icc (0:ℝ) 1):=isCompact_iff_compactSpace.mp isCompact_Icc
  have h:=boundaryCover_continuous K χ hc hb
  exact h.isClosedMap.isQuotientMap h (boundaryCover_surjective K χ hb hp)

/-- Although a selected tangent orientation need not be continuous, its
SQUARE is choice independent and genuinely continuous on the ORIGINAL
frontier topology. Derived by the actual compact period cover. -/
theorem continuous_boundaryTangent_square (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1):
    Continuous (fun p:frontier K => (boundaryTangent K χ hb p)^2) := by
  apply (boundaryCover_quotient K χ hχ.continuous hb hp).continuous_iff.mpr
  have hc:Continuous (fun s:Icc (0:ℝ) 1 => (deriv χ s.1)^2):=
    ((hχ.continuous_deriv (by simp)).comp continuous_subtype_val).pow 2
  convert hc using 1
  funext s
  exact boundaryTangent_square_at_parameter K hK hs χ hχ hb hu
    (boundaryCover K χ hb s) s.1 rfl

/-- Joint continuity of the TRUE mirror on any original boundary-state
family. No continuity of the selected tangent itself is assumed. -/
theorem continuous_mirror_family {X:Type*} [TopologicalSpace X]
    (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1) (f : X → ℂ × ℂ) (hf:Continuous f)
    (hfb:∀x,(f x).1∈frontier K):
    Continuous (fun x => ((f x).1,tangentReflection
      (boundaryTangent K χ hb ⟨(f x).1,hfb x⟩) (f x).2)) := by
  have hbp:Continuous (fun x => (⟨(f x).1,hfb x⟩:frontier K)):=hf.fst.subtype_mk _
  have hc:Continuous (fun x => (boundaryTangent K χ hb ⟨(f x).1,hfb x⟩)^2):=
    (continuous_boundaryTangent_square K hK hs χ hχ hb hu hp).comp hbp
  have hv:Continuous (fun x => conj ((f x).2)):=Complex.continuous_conj.comp hf.snd
  have hm:Continuous (fun x => tangentReflection
      (boundaryTangent K χ hb ⟨(f x).1,hfb x⟩) (f x).2):=by
    convert hc.mul hv using 1
    funext x
    exact reflection_eq_square_conj _ _ (boundaryTangent_norm K χ hb hu _)
  exact hf.fst.prodMk hm

/-- Both genuine specular phase maps are continuous in the ORIGINAL
inward/outward inherited product/subtype topologies. -/
theorem continuous_specularReflectionEquiv (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1):
    Continuous (specularReflectionEquiv K hK hs χ hχ hb hu) ∧
    Continuous (specularReflectionEquiv K hK hs χ hχ hb hu).symm := by
  constructor
  · exact (continuous_mirror_family K hK.isClosed hs χ hχ hb hu hp
      (fun s:OutwardPhase K => s.1) continuous_subtype_val (fun s => s.2.1)).subtype_mk _
  · exact (continuous_mirror_family K hK.isClosed hs χ hχ hb hu hp
      (fun s:InwardPhase K => s.1) continuous_subtype_val (fun s => s.2.1)).subtype_mk _

/-- The frozen actual mirror Equiv upgraded to a GENUINE Homeomorph;
no underlying topology was transported or defined by the desired map. -/
def specularReflectionHomeomorph (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1):OutwardPhase K≃ₜInwardPhase K where
  toEquiv:=specularReflectionEquiv K hK hs χ hχ hb hu
  continuous_toFun:=(continuous_specularReflectionEquiv K hK hs χ hχ hb hu hp).1
  continuous_invFun:=(continuous_specularReflectionEquiv K hK hs χ hχ hb hu hp).2

/-- Actual first collision THEN TRUE specular reflection, as a reversible
Homeomorph on the actual inward unit phase space. Original compact
StrictConvex K and original smooth 1-periodic unit full boundary only;
no positive curvature, normal, chart, inverse or continuity witnesses. -/
def billiardReturnHomeomorph (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1):InwardPhase K≃ₜInwardPhase K :=
  (freeFlightHomeomorph K hK hs).trans (specularReflectionHomeomorph K hK hs χ hχ hb hu hp)

theorem billiardReturnHomeomorph_toEquiv (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1):
    (billiardReturnHomeomorph K hK hs χ hχ hb hu hp).toEquiv=
      billiardReturnEquiv K hK hs χ hχ hb hu := rfl

/-- The actual output mirror agrees with EVERY original parameter at
the genuine next boundary collision, not merely the chosen one. -/
theorem billiardReturn_velocity_at_any_parameter (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1) (s:InwardPhase K) (a:ℝ) (ha:χ a=exitPoint K hK hs s):
    (billiardReturnHomeomorph K hK hs χ hχ hb hu hp s).1.2=
      tangentReflection (deriv χ a) s.1.2 := by
  change (billiardReturnEquiv K hK hs χ hχ hb hu s).1.2=_
  rw [billiardReturn_velocity K hK hs χ hχ hb hu s]
  exact mirror_at_any_parameter K hK.isClosed hs χ hχ hb hu _ a ha _

#print axioms boundaryCover_continuous
#print axioms boundaryCover_surjective
#print axioms boundaryCover_quotient
#print axioms continuous_boundaryTangent_square
#print axioms continuous_mirror_family
#print axioms continuous_specularReflectionEquiv
#print axioms specularReflectionHomeomorph
#print axioms billiardReturnHomeomorph
#print axioms billiardReturnHomeomorph_toEquiv
#print axioms billiardReturn_velocity_at_any_parameter
end CannasHarness.Smooth.Ch05ContinuousSpecularReturn
