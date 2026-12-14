import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Topology.CompactOpen

/-! The actual space of smooth real potentials on an open coordinate domain.
The topology records scales only through the compact-open topologies on the
value, first differential and Hessian, not through a global supremum norm. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000
noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace CannasHarness.Smooth.Ch19PotentialJets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Covector (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] ℝ

abbrev Hessian (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] Covector E

abbrev JetData (U : Set E) := C(U, ℝ) × C(U, Covector E) × C(U, Hessian E)

theorem actualFirst_contDiffOn {U : Set E} (hU : IsOpen U) {F : E → ℝ}
    (hF : ContDiffOn ℝ ∞ F U) : ContDiffOn ℝ 1 (fderiv ℝ F) U :=
  (hF.of_le (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl 2)).fderiv_of_isOpen hU (by decide)

theorem actualHessian_continuousOn {U : Set E} (hU : IsOpen U) {F : E → ℝ}
    (hF : ContDiffOn ℝ ∞ F U) :
    ContinuousOn (fderiv ℝ (fderiv ℝ F)) U :=
  ((actualFirst_contDiffOn hU hF).fderiv_of_isOpen (m := 0) hU (by decide)).continuousOn

def actualJet {U : Set E} (hU : IsOpen U) (F : E → ℝ)
    (hF : ContDiffOn ℝ ∞ F U) : JetData U :=
  (⟨fun x => F x, continuousOn_iff_continuous_restrict.mp hF.continuousOn⟩,
    ⟨fun x => fderiv ℝ F x,
      continuousOn_iff_continuous_restrict.mp (actualFirst_contDiffOn hU hF).continuousOn⟩,
    ⟨fun x => fderiv ℝ (fderiv ℝ F) x,
      continuousOn_iff_continuous_restrict.mp (actualHessian_continuousOn hU hF)⟩)

theorem fderiv_eqOn_of_eqOn {U : Set E} (hU : IsOpen U)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F G : E → Y} (he : EqOn F G U) :
    EqOn (fderiv ℝ F) (fderiv ℝ G) U := by
  intro x hx
  have hh : F =ᶠ[𝓝 x] G := Filter.Eventually.mono (hU.mem_nhds hx) (fun _ hy => he hy)
  exact hh.fderiv_eq

/-- Discarding values off the open domain does not identify distinct potentials,
nor retain any arbitrary choice of ambient extension. -/
theorem actualJet_eq_iff_eqOn {U : Set E} (hU : IsOpen U) {F G : E → ℝ}
    (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U) :
    actualJet hU F hF = actualJet hU G hG ↔ EqOn F G U := by
  constructor
  · intro h x hx
    exact congrArg (fun J : JetData U => J.1 ⟨x,hx⟩) h
  · intro h
    have dh := fderiv_eqOn_of_eqOn hU h
    have ddh := fderiv_eqOn_of_eqOn hU dh
    exact Prod.ext (ContinuousMap.ext (fun x => h x.2))
      (Prod.ext (ContinuousMap.ext (fun x => dh x.2))
        (ContinuousMap.ext (fun x => ddh x.2)))

abbrev Potential {U : Set E} (hU : IsOpen U) :=
  ↥(range (fun f : {F : E → ℝ // ContDiffOn ℝ ∞ F U} => actualJet hU f.1 f.2))

def actualPotential {U : Set E} (hU : IsOpen U) (F : E → ℝ)
    (hF : ContDiffOn ℝ ∞ F U) : Potential hU :=
  ⟨actualJet hU F hF, ⟨⟨F,hF⟩,rfl⟩⟩

theorem actualPotential_surjective {U : Set E} (hU : IsOpen U) :
    Function.Surjective
      (fun f : {F : E → ℝ // ContDiffOn ℝ ∞ F U} => actualPotential hU f.1 f.2) := by
  intro p
  obtain ⟨f,hf⟩ := p.2
  exact ⟨f, Subtype.ext hf⟩

theorem actualPotential_eq_iff_eqOn {U : Set E} (hU : IsOpen U)
    {F G : E → ℝ} (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U) :
    actualPotential hU F hF = actualPotential hU G hG ↔ EqOn F G U :=
  ⟨fun h => (actualJet_eq_iff_eqOn hU hF hG).mp
      (congrArg (fun p : Potential hU => p.1) h),
    fun h => Subtype.ext ((actualJet_eq_iff_eqOn hU hF hG).mpr h)⟩

def valueAt {U : Set E} {hU : IsOpen U} (p : Potential hU) (x : U) : ℝ := p.1.1 x

def firstAt {U : Set E} {hU : IsOpen U} (p : Potential hU) (x : U) : Covector E :=
  p.1.2.1 x

def hessianAt {U : Set E} {hU : IsOpen U} (p : Potential hU) (x : U) : Hessian E :=
  p.1.2.2 x

@[simp] theorem value_actualPotential {U : Set E} (hU : IsOpen U) (F : E → ℝ)
    (hF : ContDiffOn ℝ ∞ F U) (x : U) : valueAt (actualPotential hU F hF) x = F x := rfl

@[simp] theorem first_actualPotential {U : Set E} (hU : IsOpen U) (F : E → ℝ)
    (hF : ContDiffOn ℝ ∞ F U) (x : U) :
    firstAt (actualPotential hU F hF) x = fderiv ℝ F x := rfl

@[simp] theorem hessian_actualPotential {U : Set E} (hU : IsOpen U) (F : E → ℝ)
    (hF : ContDiffOn ℝ ∞ F U) (x : U) :
    hessianAt (actualPotential hU F hF) x = fderiv ℝ (fderiv ℝ F) x := rfl

/-- At precisely the actual critical points, the Hessian maps the tangent
space bijectively to the real cotangent space. -/
def Morse {U : Set E} {hU : IsOpen U} (p : Potential hU) : Prop :=
  ∀ x : U, firstAt p x = 0 → Function.Bijective (hessianAt p x)

theorem actualPotential_morse_iff {U : Set E} (hU : IsOpen U) (F : E → ℝ)
    (hF : ContDiffOn ℝ ∞ F U) :
    Morse (actualPotential hU F hF) ↔
      ∀ x ∈ U, fderiv ℝ F x = 0 → Function.Bijective (fderiv ℝ (fderiv ℝ F) x) :=
  ⟨fun h x hx => h ⟨x,hx⟩, fun h x => h x.1 x.2⟩

#print axioms actualJet_eq_iff_eqOn
#print axioms actualPotential_surjective
#print axioms actualPotential_eq_iff_eqOn
#print axioms actualPotential_morse_iff

end CannasHarness.Smooth.Ch19PotentialJets
