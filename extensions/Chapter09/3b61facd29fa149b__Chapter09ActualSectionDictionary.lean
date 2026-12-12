import CannasHarness.Chapter03NativeSectionLagrangian
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09ActualSectionDictionary
open Ch03NativeCotangentSection Ch03NativeSectionLagrangian Ch09CanonicalZeroSection
  Ch08NativeSymplecticPullback Ch07OriginalRelativePrimitive
variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => 𝓘(ℝ,CotangentModel E)
local notation "CM" => CotangentBundle E M
local instance : IsManifold IC ∞ CM:=Ch02Cotangent.cotangent_manifold
local instance dualNorm : NormedAddCommGroup (StrongDual ℝ E):=inferInstance
local instance dualSpace : NormedSpace ℝ (StrongDual ℝ E):=inferInstance

def inducedOneForm (f : M→CM) : Form E M 1:=
  Form.pullback (E := E) f (tautologicalForm (E := E) (M := M))

omit [T2Space M] in
theorem inducedOneForm_smooth (f : M→CM) (hf : ContMDiff IE IC ∞ f) :
    (inducedOneForm f).IsSmooth :=
  pullback_smooth f hf _ Ch02Cotangent.tautologicalForm_isSmooth

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- A genuine smooth section with ACTUAL projection identity is
reconstructed from its actual tautological pullback, without an assumed
one-form coordinate identification. This is support, not a C1 graph theorem. -/
theorem reconstruct_actual_section (f : M→CM) (hf : ContMDiff IE IC ∞ f)
    (hπ : (fun z : CM=>z.proj) ∘ f=id) : cotangentSection (inducedOneForm f)=f := by
  funext p
  have hb : (f p).proj=p:=congrFun hπ p
  have hd : (mfderiv IE IE ((fun z : CM=>z.proj) ∘ f) p : E→L[ℝ]E)=
      (mfderiv IC IE (fun z : CM=>z.proj) (f p) : CotangentModel E→L[ℝ]E).comp
        (mfderiv IE IC f p : E→L[ℝ]CotangentModel E):=
    mfderiv_comp p ((projection_smooth (F := E) (N := M)).mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp))
  rw [hπ,mfderiv_id] at hd
  have hval : oneCovector (E := E) (show E [⋀^Fin 1]→L[ℝ]ℝ from inducedOneForm f p)=
      (show StrongDual ℝ E from (f p).snd) := by
    ext u
    have hu:=congrArg (fun A : E→L[ℝ]E=>A u) hd
    change u=(mfderiv IC IE (fun z : CM=>z.proj) (f p) : CotangentModel E→L[ℝ]E)
      ((mfderiv IE IC f p : E→L[ℝ]CotangentModel E) u) at hu
    change (show StrongDual ℝ E from (f p).snd)
      ((mfderiv IC IE (fun z : CM=>z.proj) (f p) : CotangentModel E→L[ℝ]E)
        ((mfderiv IE IC f p : E→L[ℝ]CotangentModel E) u))=(show StrongDual ℝ E from (f p).snd) u
    rw [←hu]
  change (⟨p,oneCovector (E := E) (show E [⋀^Fin 1]→L[ℝ]ℝ from inducedOneForm f p)⟩ : CM)=f p
  rw [hval]
  rcases hfp : f p with ⟨q,η⟩
  rw [hfp] at hb
  change q=p at hb
  subst q
  rfl

omit [T2Space M] in
/-- Exact native section isotropy iff closedness of the actual one-form.
The projection identity is stated explicitly; it is NOT postulated as a
proof of the missing C1-nearby projection-diffeomorphism step of9.7. -/
theorem actual_section_closed_iff (f : M→CM) (hf : ContMDiff IE IC ∞ f)
    (hπ : (fun z : CM=>z.proj) ∘ f=id) :
    Form.pullback (E := E) f (canonicalCotangentForm (E := E) (M := M))=0 ↔
      (inducedOneForm f).IsClosed := by
  let μ:=inducedOneForm f
  have hμ : μ.IsSmooth:=inducedOneForm_smooth f hf
  have he:=reconstruct_actual_section f hf hπ
  have hn:=section_pullback_canonical μ hμ
  change Form.pullback (E := E) (cotangentSection (inducedOneForm f))
    (canonicalCotangentForm (E := E) (M := M))=-(inducedOneForm f).exteriorDerivative at hn
  rw [he] at hn
  constructor
  · intro hz
    apply closed_of_exterior_zero _ hμ
    intro p
    rw [hz] at hn
    exact neg_eq_zero.mp (congrFun hn p).symm
  · intro hc
    rw [hn]
    funext p
    exact neg_eq_zero.mpr (globally_closed_exterior _ hc p)

omit [T2Space M] in
/-- Native section dictionary with the coefficient one-form constructed
from f, not chosen. Genuine proper embedding follows separately from
sectionSubmanifold; no C1 neighborhood or graph/diffeomorphism is claimed. -/
theorem actual_section_dictionary (f : M→CM) (hf : ContMDiff IE IC ∞ f)
    (hπ : (fun z : CM=>z.proj) ∘ f=id) :
    ∃ μ : Form E M 1, μ.IsSmooth ∧ cotangentSection μ=f ∧
      (Form.pullback (E := E) f (canonicalCotangentForm (E := E) (M := M))=0 ↔ μ.IsClosed) :=
  ⟨inducedOneForm f,inducedOneForm_smooth f hf,reconstruct_actual_section f hf hπ,
    actual_section_closed_iff f hf hπ⟩

#print axioms inducedOneForm_smooth
#print axioms reconstruct_actual_section
#print axioms actual_section_closed_iff
#print axioms actual_section_dictionary
end CannasHarness.Smooth.Ch09ActualSectionDictionary
