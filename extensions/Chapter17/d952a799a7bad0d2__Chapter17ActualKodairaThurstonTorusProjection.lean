import CannasHarness.Chapter17ActualKodairaThurstonProperAction
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Native unit-period circles for the actual Kodaira–Thurston flat bundle.
The base is in the x₁,y₁ coordinates and the fiber in x₂,y₂. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

noncomputable section
open Set Function Topology

namespace CannasHarness.Ch17ActualKodairaThurston

abbrev KTRealPair := ℝ × ℝ
abbrev KTUnitCircle := AddCircle (1 : ℝ)
abbrev KTUnitTorus := KTUnitCircle × KTUnitCircle

def ktCircleProj (x : ℝ) : KTUnitCircle := x

def ktTorusProj : KTRealPair → KTUnitTorus := Prod.map ktCircleProj ktCircleProj

theorem ktCircleProj_isOpenQuotientMap : IsOpenQuotientMap ktCircleProj := by
  change IsOpenQuotientMap (QuotientAddGroup.mk : ℝ → ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ))
  exact QuotientAddGroup.isOpenQuotientMap_mk

theorem ktTorusProj_isOpenQuotientMap : IsOpenQuotientMap ktTorusProj :=
  ktCircleProj_isOpenQuotientMap.prodMap ktCircleProj_isOpenQuotientMap

@[simp] theorem ktCircle_intCast_zero (n : ℤ) : ((n : ℝ) : KTUnitCircle) = 0 :=
  (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨n,by simp [zsmul_eq_mul]⟩

theorem ktCircleProj_eq_iff (x y : ℝ) :
    ktCircleProj x = ktCircleProj y ↔ ∃ n : ℤ, y = x+n := by
  constructor
  · intro h
    have hz : ((y-x : ℝ) : KTUnitCircle) = 0 := by
      rw [AddCircle.coe_sub]
      exact sub_eq_zero.mpr h.symm
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 hz
    have he : (n : ℝ) = y-x := by simpa only [zsmul_eq_mul,mul_one] using hn
    exact ⟨n,by linarith⟩
  · rintro ⟨n,rfl⟩
    change (x : KTUnitCircle) = ((x+n : ℝ) : KTUnitCircle)
    rw [AddCircle.coe_add,ktCircle_intCast_zero,add_zero]

theorem ktTorusProj_eq_iff (x y : KTRealPair) :
    ktTorusProj x = ktTorusProj y ↔ ∃ a d : ℤ, y = (x.1+a,x.2+d) := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (ktCircleProj_eq_iff x.1 y.1).1 (congrArg Prod.fst h)
    obtain ⟨d,hd⟩ := (ktCircleProj_eq_iff x.2 y.2).1 (congrArg Prod.snd h)
    exact ⟨a,d,Prod.ext ha hd⟩
  · rintro ⟨a,d,rfl⟩
    apply Prod.ext
    · exact (ktCircleProj_eq_iff _ _).2 ⟨a,rfl⟩
    · exact (ktCircleProj_eq_iff _ _).2 ⟨d,rfl⟩

def ktRealBase (z : Phase) : KTRealPair := (z 0,z 2)
def ktRealFiber (z : Phase) : KTRealPair := (z 1,z 3)

def ktPhaseOfBaseFiber (u v : KTRealPair) : Phase := ![u.1,v.1,u.2,v.2]

@[simp] theorem ktRealBase_of_parts (u v : KTRealPair) :
    ktRealBase (ktPhaseOfBaseFiber u v) = u := by cases u; rfl

@[simp] theorem ktRealFiber_of_parts (u v : KTRealPair) :
    ktRealFiber (ktPhaseOfBaseFiber u v) = v := by cases v; rfl

@[simp] theorem ktPhaseOfBaseFiber_parts (z : Phase) :
    ktPhaseOfBaseFiber (ktRealBase z) (ktRealFiber z) = z := by
  funext i
  fin_cases i <;> rfl

theorem ktRealBase_continuous : Continuous ktRealBase :=
  (continuous_apply (0 : Fin 4)).prodMk (continuous_apply (2 : Fin 4))
theorem ktRealFiber_continuous : Continuous ktRealFiber :=
  (continuous_apply (1 : Fin 4)).prodMk (continuous_apply (3 : Fin 4))

theorem ktPhaseOfBaseFiber_continuous :
    Continuous (fun uv : KTRealPair × KTRealPair => ktPhaseOfBaseFiber uv.1 uv.2) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst.fst
  · exact continuous_snd.fst
  · exact continuous_fst.snd
  · exact continuous_snd.snd

def ktBundleBaseRaw (z : Phase) : KTUnitTorus := ktTorusProj (ktRealBase z)
def ktBundleFiberRaw (z : Phase) : KTUnitTorus := ktTorusProj (ktRealFiber z)

/-- Genuine torus automorphism induced by the integer matrix [[1,d],[0,1]]. -/
def ktTorusShear (d : ℤ) (v : KTUnitTorus) : KTUnitTorus := (v.1+d • v.2,v.2)

theorem ktTorusShear_continuous (d : ℤ) : Continuous (ktTorusShear d) :=
  (continuous_fst.add (continuous_snd.const_smul d)).prodMk continuous_snd

theorem ktTorusShear_preserves_add (d : ℤ) (v w : KTUnitTorus) :
    ktTorusShear d (v+w) = ktTorusShear d v + ktTorusShear d w := by
  apply Prod.ext <;> simp [ktTorusShear,smul_add,add_assoc,add_left_comm]

theorem ktTorusShear_composition (d e : ℤ) (v : KTUnitTorus) :
    ktTorusShear d (ktTorusShear e v) = ktTorusShear (d+e) v := by
  apply Prod.ext <;> simp [ktTorusShear,add_zsmul,add_comm,add_left_comm]

def ktTorusShearHomeomorph (d : ℤ) : KTUnitTorus ≃ₜ KTUnitTorus where
  toFun := ktTorusShear d
  invFun := ktTorusShear (-d)
  left_inv v := by rw [ktTorusShear_composition,neg_add_cancel]; simp [ktTorusShear]
  right_inv v := by rw [ktTorusShear_composition,add_neg_cancel]; simp [ktTorusShear]
  continuous_toFun := ktTorusShear_continuous d
  continuous_invFun := ktTorusShear_continuous (-d)

theorem ktRealBase_affineDeck (g : Coordinates) (z : Phase) :
    ktRealBase (affineDeck g z) = (z 0+g.a,z 2+g.d) := rfl

theorem ktBundleBaseRaw_affineDeck (g : Coordinates) (z : Phase) :
    ktBundleBaseRaw (affineDeck g z) = ktBundleBaseRaw z :=
  ((ktTorusProj_eq_iff (ktRealBase z) (ktRealBase (affineDeck g z))).2
    ⟨g.a,g.d,ktRealBase_affineDeck g z⟩).symm

/-- The true same Γ map changes the fiber by the shear determined only by d.
The b,c shifts disappear on the two native period-one circles. -/
theorem ktBundleFiberRaw_affineDeck (g : Coordinates) (z : Phase) :
    ktBundleFiberRaw (affineDeck g z) = ktTorusShear g.d (ktBundleFiberRaw z) := by
  change (((z 1 + (g.b : ℝ) + (g.d : ℝ)*z 3 : ℝ) : KTUnitCircle),
      ((z 3 + (g.c : ℝ) : ℝ) : KTUnitCircle)) =
    ((z 1 : KTUnitCircle)+g.d • (z 3 : KTUnitCircle),(z 3 : KTUnitCircle))
  rw [← zsmul_eq_mul]
  simp only [AddCircle.coe_add,ktCircle_intCast_zero,add_zero,AddCircle.coe_zsmul]

theorem ktBundleBaseRaw_smul (γ : PrintedGamma) (z : Phase) :
    ktBundleBaseRaw (γ • z) = ktBundleBaseRaw z := by
  rw [actual_gamma_smul_readout,ktBundleBaseRaw_affineDeck]

def ktBundleProjection : ActualKTQuotient → KTUnitTorus :=
  Quotient.lift ktBundleBaseRaw fun x y h => by
    obtain ⟨γ,hγ⟩ := MulAction.mem_orbit_iff.mp h
    exact (congrArg ktBundleBaseRaw hγ).symm.trans (ktBundleBaseRaw_smul γ y)

@[simp] theorem ktBundleProjection_apply (z : Phase) :
    ktBundleProjection (ktProjection z) = ktBundleBaseRaw z := rfl

theorem ktBundleProjection_continuous : Continuous ktBundleProjection :=
  ktProjection_isOpenQuotientMap.isQuotientMap.continuous_iff.2
    (ktTorusProj_isOpenQuotientMap.continuous.comp ktRealBase_continuous)

theorem ktBundleProjection_surjective : Surjective ktBundleProjection := by
  intro q
  obtain ⟨u,rfl⟩ := ktTorusProj_isOpenQuotientMap.surjective q
  refine ⟨ktProjection (ktPhaseOfBaseFiber u (0,0)),?_⟩
  simp [ktBundleBaseRaw]

#print axioms ktCircleProj_eq_iff
#print axioms ktTorusProj_isOpenQuotientMap
#print axioms ktTorusShearHomeomorph
#print axioms ktTorusShear_preserves_add
#print axioms ktBundleFiberRaw_affineDeck
#print axioms ktBundleProjection_continuous
#print axioms ktBundleProjection_surjective

end CannasHarness.Ch17ActualKodairaThurston
