import CannasHarness.Chapter28ActualMarkedCenterHalfSkew
import CannasHarness.Chapter28ActualOrbitDualSectionAlgebra

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open LinearMap (BilinForm)
namespace CannasHarness.Chapter28ActualOrbitIsotropicDualSection
open CannasHarness.Chapter28ActualMarkedCenterHalfSkew
open CannasHarness.Chapter28ActualOrbitDualSectionAlgebra

variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]
local notation U "ᵒ[" B "]" => Submodule.orthogonalBilin B U
local notation "D[" U "]" => (U→L[ℝ]ℝ)

/-- Finite-dimensional evaluation against the actual continuous
covectors of U. This is the canonical double-dual isomorphism
followed by precomposition with the continuous-to-linear inverse. -/
def actualOrbitContinuousDualEvaluation (U:Submodule ℝ E) : U≃ₗ[ℝ](D[U] →ₗ[ℝ]ℝ) :=
  (Module.evalEquiv ℝ U).trans
    ((LinearMap.toContinuousLinearMap : (U→ₗ[ℝ]ℝ)≃ₗ[ℝ] D[U]).symm.dualMap)

theorem actualOrbitContinuousDualEvaluation_eval (U:Submodule ℝ E)
    (u:U) (f:D[U]) : actualOrbitContinuousDualEvaluation U u f=f u := rfl

omit [FiniteDimensional ℝ E] in
/-- The former section's actual pairing with itself in the
unchanged ambient form. -/
def actualOrbitSectionResidual (B:BilinForm ℝ E) (U Z:Submodule ℝ E)
    (S:D[U] →ₗ[ℝ]Z) : BilinForm ℝ D[U] :=
  B.comp (Z.subtype.comp S) (Z.subtype.comp S)

/-- The previous half-slope with the true continuous dual
evaluation. The positive sign pairs the correction with the
second covector in the positive ambient first slot. -/
def actualOrbitSectionHalfSlope (B:BilinForm ℝ E) (U Z:Submodule ℝ E)
    (S:D[U] →ₗ[ℝ]Z) : D[U] →ₗ[ℝ]U :=
  centerHalfSlope (actualOrbitContinuousDualEvaluation U) (actualOrbitSectionResidual B U Z S)

theorem actualOrbitSectionHalfSlope_eval (B:BilinForm ℝ E) (U Z:Submodule ℝ E)
    (S:D[U] →ₗ[ℝ]Z) (f g:D[U]) :
    g (actualOrbitSectionHalfSlope B U Z S f)=(1/2:ℝ)*B (S f).val (S g).val := by
  exact centerHalfSlope_eval (actualOrbitContinuousDualEvaluation U)
    (actualOrbitSectionResidual B U Z S) f g

/-- The actual new section S+K, changing the old values only by
vectors in the actual original orbit tangent. -/
def actualOrbitIsotropicCorrection (B:BilinForm ℝ E) (U Z:Submodule ℝ E)
    (hUZ:U≤Z) (S:D[U] →ₗ[ℝ]Z) : D[U] →ₗ[ℝ]Z :=
  S+(Submodule.inclusion hUZ).comp (actualOrbitSectionHalfSlope B U Z S)

theorem actualOrbitIsotropicCorrection_val (B:BilinForm ℝ E) (U Z:Submodule ℝ E)
    (hUZ:U≤Z) (S:D[U] →ₗ[ℝ]Z) (f:D[U]) :
    (actualOrbitIsotropicCorrection B U Z hUZ S f).val =
      (S f).val+(actualOrbitSectionHalfSlope B U Z S f).val := rfl

/-- The corrected literal right inverse still reads f and its entire
image is isotropic, not just each diagonal value. -/
theorem actualOrbitIsotropicCorrection_spec (B:BilinForm ℝ E) (hB:B.IsAlt)
    (U Z:Submodule ℝ E) (hU:U≤Uᵒ[B]) (hUZ:U≤Z)
    (S:D[U] →ₗ[ℝ]Z) (hS:∀f:D[U],actualOrbitDualRead B U Z (S f)=f) :
    let C := actualOrbitIsotropicCorrection B U Z hUZ S
    (∀f:D[U],actualOrbitDualRead B U Z (C f)=f) ∧
    (∀f g:D[U],B (C f).val (C g).val=0) := by
  let C := actualOrbitIsotropicCorrection B U Z hUZ S
  let K := actualOrbitSectionHalfSlope B U Z S
  have hC (f:D[U]) : (C f).val=(S f).val+(K f).val :=
    actualOrbitIsotropicCorrection_val B U Z hUZ S f
  have hPair (f:D[U]) (u:U) : B (S f).val u.val=f u :=
    congrArg (fun l:D[U]↦l u) (hS f)
  have hSwap (u:U) (f:D[U]) : B u.val (S f).val= -f u := by
    rw [←hB.neg_eq (S f).val u.val,hPair]
  have hZero (u v:U) : B u.val v.val=0 := hU v.property u.val u.property
  have hK (f g:D[U]) : g (K f)=(1/2:ℝ)*B (S f).val (S g).val :=
    actualOrbitSectionHalfSlope_eval B U Z S f g
  constructor
  · intro f
    apply ContinuousLinearMap.ext
    intro u
    change B (C f).val u.val=f u
    rw [hC,map_add,LinearMap.add_apply,hPair,hZero,add_zero]
  · intro f g
    change B (C f).val (C g).val=0
    rw [hC f,hC g]
    simp only [map_add,LinearMap.add_apply,hPair,hSwap,hZero,add_zero]
    rw [hK,hK,←hB.neg_eq (S f).val (S g).val]
    ring

/-- The addition cannot destroy true pointwise fixity: the same
native linear map fixes both the old section and every orbital
tangent vector used for the actual correction. -/
theorem actualOrbitIsotropicCorrection_fixed (B:BilinForm ℝ E)
    (U Z:Submodule ℝ E) (hUZ:U≤Z) (S:D[U] →ₗ[ℝ]Z)
    (ρ:E→ₗ[ℝ]E) (hU:∀u:U,ρ u.val=u.val) (hS:∀f:D[U],ρ (S f).val=(S f).val)
    (f:D[U]) :
    ρ (actualOrbitIsotropicCorrection B U Z hUZ S f).val=
      (actualOrbitIsotropicCorrection B U Z hUZ S f).val := by
  rw [actualOrbitIsotropicCorrection_val,map_add,hS,hU]

/-- Exact symplectic orthogonality as an equality of the original
ambient subspaces, not only a dimension identity. Every actual
vector in W-orthogonal splits by subtracting the section of its
own actual readout. -/
theorem actualOrbitSection_sup_eq_originalOrthogonal (B:BilinForm ℝ E)
    (U W:Submodule ℝ E) (hUZ:U≤Wᵒ[B])
    (hKer:∀z:Wᵒ[B],actualOrbitDualRead B U (Wᵒ[B]) z=0 ↔ z.val∈U)
    (C:D[U] →ₗ[ℝ](Wᵒ[B])) (hC:∀f:D[U],actualOrbitDualRead B U (Wᵒ[B]) (C f)=f) :
    let Y := ((Wᵒ[B]).subtype.comp C).range
    U⊔Y=Wᵒ[B] := by
  let Z := Wᵒ[B]
  let Y := (Z.subtype.comp C).range
  let A := actualOrbitDualRead B U Z
  change U⊔Y=Z
  apply le_antisymm
  · apply sup_le hUZ
    rintro _ ⟨f,rfl⟩
    exact (C f).property
  · intro z hz
    let q:Z := ⟨z,hz⟩
    have hu : (q-C (A q)).val∈U := (hKer _).mp (by
      change A (q-C (A q))=0
      rw [map_sub,show A (C (A q))=A q from hC (A q),sub_self])
    have hY : (C (A q)).val∈Y := ⟨A q,rfl⟩
    refine Submodule.mem_sup.mpr ⟨(q-C (A q)).val,hu,(C (A q)).val,hY,?_⟩
    change z-(C (A q)).val+(C (A q)).val=z
    exact sub_add_cancel _ _

/-- The exact signed tensor in the actual ambient space. The
canonical block has value f(v)-g(u) precisely because the
original covector occupies the first form slot. -/
theorem actualOrbitIsotropicSplit_tensor (B:BilinForm ℝ E) (hB:B.IsAlt)
    (U W:Submodule ℝ E) (hU:U≤Uᵒ[B]) (hUW:W≤Uᵒ[B])
    (C:D[U] →ₗ[ℝ](Wᵒ[B]))
    (hC:∀f:D[U],actualOrbitDualRead B U (Wᵒ[B]) (C f)=f)
    (hCY:∀f g:D[U],B (C f).val (C g).val=0)
    (u v:U) (f g:D[U]) (w z:W) :
    B (u.val+(C f).val+w.val) (v.val+(C g).val+z.val)
      = f v-g u+(B.restrict W) w z := by
  have hUU (a b:U) : B a.val b.val=0 := hU b.property a.val a.property
  have hL (a:U) (b:W) : B a.val b.val=0 := hUW b.property a.val a.property
  have hR (a:W) (b:U) : B a.val b.val=0 := hB.isRefl b.val a.val (hL b a)
  have hWL (a:W) (b:D[U]) : B a.val (C b).val=0 := (C b).property a.val a.property
  have hWR (a:D[U]) (b:W) : B (C a).val b.val=0 := hB.isRefl b.val (C a).val (hWL b a)
  have hPair (a:D[U]) (b:U) : B (C a).val b.val=a b := congrArg (fun l:D[U]↦l b) (hC a)
  have hPair' (a:U) (b:D[U]) : B a.val (C b).val= -b a := by
    rw [←hB.neg_eq (C b).val a.val,hPair]
  change B (u.val+(C f).val+w.val) (v.val+(C g).val+z.val)=f v-g u+B w.val z.val
  simp only [map_add,LinearMap.add_apply,hUU,hL,hR,hWL,hWR,hPair,hPair',hCY,zero_add,add_zero]
  ring

#print axioms actualOrbitContinuousDualEvaluation_eval
#print axioms actualOrbitSectionHalfSlope_eval
#print axioms actualOrbitIsotropicCorrection_spec
#print axioms actualOrbitIsotropicCorrection_fixed
#print axioms actualOrbitSection_sup_eq_originalOrthogonal
#print axioms actualOrbitIsotropicSplit_tensor
end CannasHarness.Chapter28ActualOrbitIsotropicDualSection
