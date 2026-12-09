import CannasHarness.CodexAIGCChapter29NativeHirzebruchOneTopology
import CannasHarness.CodexAIGCChapter29NativeHirzebruchResidualAction

/-! The literal residual rotations in the degree-one normalized and
incidence coordinates. These formulas use the original action
already descended on the Hamiltonian quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

open Set Topology
open CannasHarness.Smooth CannasHarness.Smooth.Ch11Sphere CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

attribute [local instance] hopfProjectiveTopology

private theorem hirzOneSphereInverse_val (s : HirzSpheres) :
    ((hirzLevelSpheresHomeomorph 1).symm s).val =
      (complexCoordinates 1 s.1.val,
        hirzRadial (hirzRadius 1 ⟨complexCoordinates 1 s.1.val,hopfUnitNormSq s.1⟩)
          (complexCoordinates 1 s.2.val)) := rfl

theorem hirzOneResidualOnSpheres (g : HirzTorus) (z : HirzLevel 1) :
    (hirzLevelSpheresHomeomorph 1) (hirzResidualLevel 1 g z) =
      (hirzDiagonalSphere g.2 1 ((hirzLevelSpheresHomeomorph 1) z).1,
        hirzDiagonalSphere g.1 1 ((hirzLevelSpheresHomeomorph 1) z).2) := by
  let e := hirzLevelSpheresHomeomorph 1
  let s := e z
  let u := hirzDiagonalSphere g.2 1 s.1
  let v := hirzDiagonalSphere g.1 1 s.2
  let R (p : ReebUnitSphere 1) := hirzRadius 1 ⟨complexCoordinates 1 p.val,hopfUnitNormSq p⟩
  have hr : R u = R s.1 := by
    have hu : hopfCoord0 u = (g.2:ℂ)*hopfCoord0 s.1 := hirzDiagonalSphere_0 _ _ _
    change Real.sqrt ((↑(1:ℕ):ℝ)+1-(↑(1:ℕ):ℝ)*Complex.normSq (hopfCoord0 u)) = _
    rw [hu,Complex.normSq_mul,g.2.normSq_coe,one_mul]
    rfl
  apply e.symm.injective
  rw [Homeomorph.symm_apply_apply]
  apply Subtype.ext
  have H := (congrArg Subtype.val (e.symm_apply_apply z)).symm.trans (hirzOneSphereInverse_val s)
  change hirzResidualScale g z.val = ((hirzLevelSpheresHomeomorph 1).symm (u,v)).val
  rw [H,hirzOneSphereInverse_val]
  change hirzResidualScale g (complexCoordinates 1 s.1.val,hirzRadial (R s.1)
    (complexCoordinates 1 s.2.val)) = (complexCoordinates 1 u.val,
      hirzRadial (R u) (complexCoordinates 1 v.val))
  rw [hr]
  apply Prod.ext
  · funext i
    fin_cases i
    · exact (hirzDiagonalSphere_0 g.2 1 s.1).symm
    · exact ((hirzDiagonalSphere_1 g.2 1 s.1).trans (one_mul _)).symm
  · funext i
    fin_cases i
    · change (g.1:ℂ)*((R s.1:ℂ)*hopfCoord0 s.2) = (R s.1:ℂ)*hopfCoord0 v
      rw [hirzDiagonalSphere_0]
      ring
    · change (R s.1:ℂ)*hopfCoord1 s.2 = (R s.1:ℂ)*hopfCoord1 v
      rw [hirzDiagonalSphere_1,Circle.coe_one,one_mul]

def hirzOneResidualTriple (g : HirzTorus) (x : HopfCoords 2) : HopfCoords 2 :=
  ![(g.1:ℂ)*x 0,x 1,(g.2:ℂ)*x 2]

def hirzOneResidualBase (g : HirzTorus) (v : HopfCoords 1) : HopfCoords 1 :=
  ![(g.1:ℂ)*v 0,v 1]

theorem hirzOneTriple_residual (g : HirzTorus) (s : HirzSpheres) :
    hirzOneTriple (hirzDiagonalSphere g.2 1 s.1,hirzDiagonalSphere g.1 1 s.2) =
      hirzOneResidualTriple g (hirzOneTriple s) := by
  funext i
  fin_cases i
  · change hopfCoord1 (hirzDiagonalSphere g.2 1 s.1)*hopfCoord0 (hirzDiagonalSphere g.1 1 s.2) =
      (g.1:ℂ)*(hopfCoord1 s.1*hopfCoord0 s.2)
    rw [hirzDiagonalSphere_1,hirzDiagonalSphere_0,Circle.coe_one,one_mul]
    ring
  · change hopfCoord1 (hirzDiagonalSphere g.2 1 s.1)*hopfCoord1 (hirzDiagonalSphere g.1 1 s.2) =
      hopfCoord1 s.1*hopfCoord1 s.2
    rw [hirzDiagonalSphere_1,hirzDiagonalSphere_1,Circle.coe_one,one_mul,one_mul]
  · exact hirzDiagonalSphere_0 _ _ _

theorem hirzOneBase_residual (g : HirzTorus) (p : ReebUnitSphere 1) :
    complexCoordinates 1 (hirzDiagonalSphere g.1 1 p).val =
      hirzOneResidualBase g (complexCoordinates 1 p.val) := by
  funext i
  fin_cases i
  · exact hirzDiagonalSphere_0 _ _ _
  · exact (hirzDiagonalSphere_1 _ _ _).trans (one_mul _)

theorem hirzOneResidualFormula (g : HirzTorus) (z : HirzLevel 1) :
    let s := (hirzLevelSpheresHomeomorph 1) z
    let x := hirzOneResidualTriple g (hirzOneTriple s)
    let v := hirzOneResidualBase g (complexCoordinates 1 s.2.val)
    ∃ (hx : x ≠ 0) (hv : v ≠ 0),
      (hirzOneIncidenceHomeomorph (hirzResidualAction 1 g (hirzClass 1 z))).val =
        (Projectivization.mk ℂ x hx,Projectivization.mk ℂ v hv) := by
  let s := (hirzLevelSpheresHomeomorph 1) z
  let t := (hirzDiagonalSphere g.2 1 s.1,hirzDiagonalSphere g.1 1 s.2)
  have e : hirzOneTriple t = hirzOneResidualTriple g (hirzOneTriple s) :=
    hirzOneTriple_residual _ _
  have f : complexCoordinates 1 t.2.val = hirzOneResidualBase g (complexCoordinates 1 s.2.val) :=
    hirzOneBase_residual _ _
  have ht₁ : hirzOneTriple t ≠ 0 := hirzOneTriple_ne_zero t
  have ht₂ : complexCoordinates 1 t.2.val ≠ 0 := by
    obtain ⟨i,hi⟩ := exists_hopfPivot 1 t.2
    exact fun h ↦ hi (congrFun h i)
  refine ⟨e ▸ ht₁,f ▸ ht₂,?_⟩
  rw [hirzResidualAction_class]
  change (hirzOneIncidenceHomeomorph (Quotient.mk (hirzOrbitRel 1) (hirzResidualLevel 1 g z))).val = _
  rw [hirzOneIncidenceHomeomorph_class]
  change (hirzOneSphereToIncidence ((hirzLevelSpheresHomeomorph 1) (hirzResidualLevel 1 g z))).val = _
  rw [hirzOneResidualOnSpheres]
  change (Projectivization.mk ℂ (hirzOneTriple t) ht₁,Projectivization.mk ℂ
    (complexCoordinates 1 t.2.val) ht₂) = _
  apply Prod.ext
  · exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨1,by rw [one_smul,e]⟩
  · exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨1,by rw [one_smul,f]⟩

end CannasHarness.Delzant.Ch29Hirzebruch
