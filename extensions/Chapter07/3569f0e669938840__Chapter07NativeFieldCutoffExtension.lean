import CannasHarness.Chapter06TimeSectionSuspension
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch07NativeFieldCutoffExtension
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IS" => ModelWithCorners.prod IR IE
local notation "IP" => 𝓘(ℝ,ℝ×E)

local instance chartedProd : ChartedSpace (ℝ×E) (ℝ×M) := by
  change ChartedSpace (ModelProd ℝ E) (ℝ×M)
  infer_instance
local instance productManifold : IsManifold IP ∞ (ℝ×M) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := IR) (I' := IE) ℝ M

/-- Actual zero-clock suspension on an open domain preserves genuine
native bundle smoothness; no product-topology substitute is used. -/
theorem zeroSuspension_smoothOn (X : ℝ→(x : M)→TangentSpace IE x)
    (O : Set (ℝ×M))
    (hX : ContMDiffOn IS (IE).tangent ∞
      (fun z : ℝ×M=>(⟨z.2,X z.1 z.2⟩ : TangentBundle IE M)) O) :
    ContMDiffOn IP (IP).tangent ∞
      (fun z : ℝ×M=>(⟨z,(0,show E from X z.1 z.2)⟩ : TangentBundle IP (ℝ×M))) O := by
  have hT : ContMDiff IS (IR).tangent ∞
      (fun z : ℝ×M=>(⟨z.1,0⟩ : TangentBundle IR ℝ)) :=
    (contMDiff_zeroSection ℝ (TangentSpace IR)).comp contMDiff_fst
  have hInv : ContMDiff ((IR).tangent.prod (IE).tangent) (IS).tangent ∞
      (equivTangentBundleProd IR ℝ IE M).symm := contMDiff_equivTangentBundleProd_symm
  have h := hInv.comp_contMDiffOn (hT.contMDiffOn.prodMk hX)
  change ContMDiffOn IS (IS).tangent ∞
    (fun z : ℝ×M=>(⟨z,(0,show E from X z.1 z.2)⟩ : TangentBundle IS (ℝ×M))) O at h
  simpa only [←modelWithCornersSelf_prod] using h

def cutField (ρ : ℝ×M→ℝ) (X : ℝ→(x : M)→TangentSpace IE x)
    (t : ℝ) (x : M) : TangentSpace IE x := ρ (t,x)•X t x

/-- A smooth cutoff whose ENTIRE closed support lies inside the true
local smooth field domain gives a global smooth native suspension.
This proves the actual zero-extension across its boundary. -/
theorem cutoff_zeroSuspension_smooth
    (X : ℝ→(x : M)→TangentSpace IE x) (O : Set (ℝ×M)) (hO : IsOpen O)
    (hX : ContMDiffOn IS (IE).tangent ∞
      (fun z : ℝ×M=>(⟨z.2,X z.1 z.2⟩ : TangentBundle IE M)) O)
    (ρ : ℝ×M→ℝ) (hρ : ContMDiff IP IR ∞ ρ) (hsupp : tsupport ρ⊆O) :
    ContMDiff IP (IP).tangent ∞
      (fun z : ℝ×M=>(⟨z,(0,show E from cutField ρ X z.1 z.2)⟩ :
        TangentBundle IP (ℝ×M))) := by
  have hS := hρ.contMDiffOn.smul_section_of_tsupport hO hsupp (zeroSuspension_smoothOn X O hX)
  have heq :
      (fun z : ℝ×M=>(⟨z,ρ z•(0,show E from X z.1 z.2)⟩ : TangentBundle IP (ℝ×M)))=
      (fun z : ℝ×M=>(⟨z,(0,show E from cutField ρ X z.1 z.2)⟩ : TangentBundle IP (ℝ×M))) := by
    funext z
    apply congrArg (fun v : ℝ×E=>(⟨z,v⟩ : TangentBundle IP (ℝ×M)))
    change (ρ z•(0 : ℝ),ρ z•(show E from X z.1 z.2))=(0,ρ z•(show E from X z.1 z.2))
    rw [smul_zero]
  rw [←heq]
  exact hS

/-- The actual global native spatial tangent map of the compactly
extended field follows by the genuine tangent product equivalence. -/
theorem cutoff_spatial_section_smooth
    (X : ℝ→(x : M)→TangentSpace IE x) (O : Set (ℝ×M)) (hO : IsOpen O)
    (hX : ContMDiffOn IS (IE).tangent ∞
      (fun z : ℝ×M=>(⟨z.2,X z.1 z.2⟩ : TangentBundle IE M)) O)
    (ρ : ℝ×M→ℝ) (hρ : ContMDiff IP IR ∞ ρ) (hsupp : tsupport ρ⊆O) :
    ContMDiff IP (IE).tangent ∞
      (fun z : ℝ×M=>(⟨z.2,cutField ρ X z.1 z.2⟩ : TangentBundle IE M)) := by
  have hZ := cutoff_zeroSuspension_smooth X O hO hX ρ hρ hsupp
  have hE : ContMDiff (IP).tangent ((IR).tangent.prod (IE).tangent) ∞
      (equivTangentBundleProd IR ℝ IE M) := by
    simpa only [←modelWithCornersSelf_prod] using
      (contMDiff_equivTangentBundleProd (I := IR) (I' := IE) (M := ℝ) (M' := M) (n := ∞))
  have h := (hE.comp hZ).snd
  change ContMDiff IP (IE).tangent ∞
    (fun z : ℝ×M=>(⟨z.2,cutField ρ X z.1 z.2⟩ : TangentBundle IE M)) at h
  exact h

#print axioms zeroSuspension_smoothOn
#print axioms cutoff_zeroSuspension_smooth
#print axioms cutoff_spatial_section_smooth
end CannasHarness.Smooth.Ch07NativeFieldCutoffExtension
