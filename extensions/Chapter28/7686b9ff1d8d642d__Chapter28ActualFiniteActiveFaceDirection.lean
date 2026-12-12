import CannasHarness.Chapter29FiniteFacetSupportPolar
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
namespace CannasHarness.Chapter28ActualFiniteActiveFaceDirection
open CannasHarness.Chapter29FiniteFacetSupportPolar

variable {A E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (ν:A→E) (b:A→ℝ) (rows:Finset A) (x:E→L[ℝ]ℝ)

/-- The actual linear span of all normals of the tight rows at x. -/
def actualFiniteActiveNormalSpan : Submodule ℝ E :=
  Submodule.span ℝ {v:E|∃ a∈rows,x (ν a)=b a ∧ ν a=v}

/-- The genuine equality face at x, with every original finite
inequality kept and exactly the rows tight at x required equal. -/
def actualFiniteActiveEqualityFace : Set (E→L[ℝ]ℝ) :=
  {y | y∈finiteHalfspacePolytope ν b rows ∧ ∀a∈rows,x (ν a)=b a→y (ν a)=b a}

/-- Its direction space, using the actual differences from x and
the identical real covectors, viewed algebraically. -/
def actualFiniteActiveFaceDirection : Submodule ℝ (Module.Dual ℝ E) :=
  Submodule.span ℝ ((fun y:E→L[ℝ]ℝ↦(y-x).toLinearMap) '' actualFiniteActiveEqualityFace ν b rows x)

variable [FiniteDimensional ℝ E]

/-- The true active equality face has precisely the annihilator of
its active normal span as direction space. The reverse inclusion
takes an actual small ray in the entire finite polytope and stays
on every tight row; it assumes neither a normal fan nor active
linear independence. -/
theorem actualFiniteActiveFaceDirection_eq_annihilator
    (hx:x∈finiteHalfspacePolytope ν b rows) :
    actualFiniteActiveFaceDirection ν b rows x=(actualFiniteActiveNormalSpan ν b rows x).dualAnnihilator := by
  let V := actualFiniteActiveNormalSpan ν b rows x
  let L := actualFiniteActiveFaceDirection ν b rows x
  change L=V.dualAnnihilator
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro f ⟨y,hy,rfl⟩
    have hK : V≤(y-x).toLinearMap.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,ha,rfl⟩
      change y (ν i)-x (ν i)=0
      rw [hy.2 i hi ha,ha,sub_self]
    exact (Submodule.mem_dualAnnihilator (W:=V) _).mpr (fun v hv↦hK hv)
  · intro f hf
    let d := f.toContinuousLinearMap
    have hV (i:A) (hi:i∈rows) (ha:x (ν i)=b i) : d (ν i)=0 :=
      (Submodule.mem_dualAnnihilator (W:=V) f).mp hf _ (Submodule.subset_span ⟨i,hi,ha,rfl⟩)
    obtain ⟨r,hr,hR⟩ := nativeFiniteFeasibleDirection ν b rows x d hx (fun i hi h↦(hV i hi h).le)
    let t := r/2
    have ht : 0<t := by dsimp [t]; linarith
    have htr : t<r := by dsimp [t]; linarith
    let y := x+t•d
    have hy : y∈actualFiniteActiveEqualityFace ν b rows x := by
      refine ⟨hR t ⟨ht.le,htr⟩,?_⟩
      intro i hi ha
      change x (ν i)+t*d (ν i)=b i
      rw [hV i hi ha,mul_zero,add_zero,ha]
    have hspan : (y-x).toLinearMap∈L := Submodule.subset_span ⟨y,hy,rfl⟩
    have he : (y-x).toLinearMap=t•f := by
      apply LinearMap.ext
      intro v
      change x v+t*f v-x v=t*f v
      ring
    have hrem : (t⁻¹:ℝ)•(y-x).toLinearMap=f := by rw [he,smul_smul,inv_mul_cancel₀ ht.ne',one_smul]
    exact hrem ▸ L.smul_mem (t⁻¹:ℝ) hspan

/-- The codimension of the actual active-equality face is exactly
the real rank of its literal supporting normals, even with
redundant or dependent tight rows. -/
theorem actualFiniteActiveFace_finrank_add_normalSpan
    (hx:x∈finiteHalfspacePolytope ν b rows) :
    finrank ℝ (actualFiniteActiveNormalSpan ν b rows x)+
      finrank ℝ (actualFiniteActiveFaceDirection ν b rows x)=finrank ℝ E := by
  rw [actualFiniteActiveFaceDirection_eq_annihilator ν b rows x hx]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq _

#print axioms actualFiniteActiveFaceDirection_eq_annihilator
#print axioms actualFiniteActiveFace_finrank_add_normalSpan
end CannasHarness.Chapter28ActualFiniteActiveFaceDirection
