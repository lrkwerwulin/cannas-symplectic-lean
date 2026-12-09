import Mathlib.Analysis.Complex.Circle
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Analysis.Convex.Hull

/-! Cannas Homework 22.3(b), frozen p198:b001–b004: actual
two-circle level equations in complex four-space for the prescribed
trapezoids. Exact moment-coordinate image at the set level. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

open Set Metric Topology
open scoped Topology

namespace CannasHarness.Delzant.Ch29Hirzebruch

abbrev HirzPair := Fin 2 → ℂ
abbrev HirzAmbient := HirzPair × HirzPair
abbrev HirzTorus := Circle × Circle

def hirzEnergy (p : HirzPair) : ℝ := Complex.normSq (p 0) + Complex.normSq (p 1)

theorem hirzEnergy_continuous : Continuous hirzEnergy :=
  (Complex.continuous_normSq.comp (continuous_apply (0 : Fin 2))).add
    (Complex.continuous_normSq.comp (continuous_apply (1 : Fin 2)))

/-- Literal common zero set of the two shifted weighted quadratic
functions. The second pair will form the projective base. -/
def hirzConstraint (n : ℕ) (z : HirzAmbient) : ℝ × ℝ :=
  (hirzEnergy z.1-1,hirzEnergy z.2+(n:ℝ)*Complex.normSq (z.1 0)-((n:ℝ)+1))

abbrev HirzLevel (n : ℕ) := {z : HirzAmbient // hirzConstraint n z = 0}

theorem hirzLevel_energy₁ (n : ℕ) (z : HirzLevel n) : hirzEnergy z.val.1 = 1 := by
  have h : hirzEnergy z.val.1-1 = 0 := congrArg Prod.fst z.property
  linarith only [h]

theorem hirzLevel_energy₂ (n : ℕ) (z : HirzLevel n) :
    hirzEnergy z.val.2 + (n:ℝ)*Complex.normSq (z.val.1 0) = n+1 := by
  have h : hirzEnergy z.val.2+(n:ℝ)*Complex.normSq (z.val.1 0)-((n:ℝ)+1) = 0 :=
    congrArg Prod.snd z.property
  linarith only [h]

theorem hirzLevel_norm_le (n : ℕ) (z : HirzLevel n) : Complex.normSq (z.val.1 0) ≤ 1 := by
  have h := hirzLevel_energy₁ n z
  unfold hirzEnergy at h
  linarith only [h,Complex.normSq_nonneg (z.val.1 1)]

theorem hirzLevel_energy₂_pos (n : ℕ) (z : HirzLevel n) :
    0 < hirzEnergy z.val.2 := by
  have h := hirzLevel_energy₂ n z
  have hn : (n:ℝ)*Complex.normSq (z.val.1 0) ≤ (n:ℝ) :=
    mul_le_of_le_one_right (by positivity) (hirzLevel_norm_le n z)
  linarith only [h,hn]

/-- The actual weight matrix: first circle has weights (1,1,0,0);
second circle has weights (n,0,1,1). -/
def hirzScale (n : ℕ) (g : HirzTorus) (z : HirzAmbient) : HirzAmbient :=
  (![(((g.1 * g.2^n : Circle) : ℂ) * z.1 0),((g.1 : ℂ) * z.1 1)],
   ![((g.2 : ℂ) * z.2 0),((g.2 : ℂ) * z.2 1)])

theorem hirzScale_one (n : ℕ) (z : HirzAmbient) : hirzScale n 1 z = z := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> simp [hirzScale]

theorem hirzScale_mul (n : ℕ) (g h : HirzTorus) (z : HirzAmbient) :
    hirzScale n (g*h) z = hirzScale n g (hirzScale n h z) := by
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp [hirzScale,mul_pow,mul_assoc,mul_left_comm]

theorem hirzConstraint_scale (n : ℕ) (g : HirzTorus) (z : HirzAmbient) :
    hirzConstraint n (hirzScale n g z) = hirzConstraint n z := by
  have h (a : Circle) (b : ℂ) : Complex.normSq ((a : ℂ)*b) = Complex.normSq b := by
    rw [Complex.normSq_mul,a.normSq_coe,one_mul]
  change
    (Complex.normSq (((g.1 * g.2^n : Circle):ℂ)*z.1 0)+Complex.normSq ((g.1:ℂ)*z.1 1)-1,
      Complex.normSq ((g.2:ℂ)*z.2 0)+Complex.normSq ((g.2:ℂ)*z.2 1)+
        (n:ℝ)*Complex.normSq (((g.1 * g.2^n : Circle):ℂ)*z.1 0)-((n:ℝ)+1)) =
      hirzConstraint n z
  simp only [h,hirzConstraint,hirzEnergy]

@[reducible] def hirzLevelAction (n : ℕ) : MulAction HirzTorus (HirzLevel n) where
  smul g z := ⟨hirzScale n g z.val,(hirzConstraint_scale n g z.val).trans z.property⟩
  one_smul z := Subtype.ext (hirzScale_one n z.val)
  mul_smul g h z := Subtype.ext (hirzScale_mul n g h z.val)

def hirzOrbitRel (n : ℕ) : Setoid (HirzLevel n) :=
  letI := hirzLevelAction n
  MulAction.orbitRel HirzTorus (HirzLevel n)

/-- Actual compact-circle quotient here, with the literal quotient
topology, not a newly chosen carrier called Hirzebruch. -/
abbrev HirzQuotient (n : ℕ) := Quotient (hirzOrbitRel n)

theorem hirzOrbitRel_iff (n : ℕ) (x y : HirzLevel n) :
    hirzOrbitRel n x y ↔ ∃ g : HirzTorus, hirzScale n g y.val = x.val := by
  letI := hirzLevelAction n
  change MulAction.orbitRel HirzTorus (HirzLevel n) x y ↔ _
  rw [MulAction.orbitRel_apply,MulAction.mem_orbit_iff]
  exact ⟨fun ⟨g,h⟩ ↦ ⟨g,congrArg Subtype.val h⟩,fun ⟨g,h⟩ ↦ ⟨g,Subtype.ext h⟩⟩

/-- Unshifted positive moment coordinates for the two residual
coordinate circles, in the textbook trapezoid normalization. -/
def hirzMomentCoords (n : ℕ) (z : HirzLevel n) : ℝ × ℝ :=
  (Complex.normSq (z.val.2 0),Complex.normSq (z.val.1 0))

theorem hirzMomentCoords_sameOrbit (n : ℕ) (x y : HirzLevel n) (h : hirzOrbitRel n x y) :
    hirzMomentCoords n x = hirzMomentCoords n y := by
  obtain ⟨g,hg⟩ := (hirzOrbitRel_iff n x y).1 h
  unfold hirzMomentCoords
  rw [← hg]
  change (Complex.normSq ((g.2 : ℂ)*y.val.2 0),
    Complex.normSq (((g.1*g.2^n : Circle) : ℂ)*y.val.1 0)) = _
  rw [Complex.normSq_mul,Complex.normSq_mul,Circle.normSq_coe,Circle.normSq_coe,one_mul,one_mul]

def hirzQuotientMoment (n : ℕ) : HirzQuotient n → ℝ × ℝ :=
  Quotient.lift (hirzMomentCoords n) (hirzMomentCoords_sameOrbit n)

theorem hirzQuotientMoment_continuous (n : ℕ) : Continuous (hirzQuotientMoment n) := by
  have h₁ : Continuous (fun z : HirzLevel n ↦ z.val.2 0) :=
    (continuous_apply (0 : Fin 2)).comp (continuous_snd.comp continuous_subtype_val)
  have h₂ : Continuous (fun z : HirzLevel n ↦ z.val.1 0) :=
    (continuous_apply (0 : Fin 2)).comp (continuous_fst.comp continuous_subtype_val)
  exact (show Continuous (hirzMomentCoords n) from
    (Complex.continuous_normSq.comp h₁).prodMk (Complex.continuous_normSq.comp h₂)).quotient_lift _
/-- The four facet inequalities of the precise printed trapezoid. -/
def hirzTrapezoid (n : ℕ) : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.2 ≤ 1 ∧ z.1 + (n:ℝ)*z.2 ≤ n+1}

theorem hirzMomentCoords_range (n : ℕ) : range (hirzMomentCoords n) = hirzTrapezoid n := by
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    have h₂ := hirzLevel_energy₂ n z
    unfold hirzEnergy at h₂
    exact ⟨Complex.normSq_nonneg _,Complex.normSq_nonneg _,hirzLevel_norm_le n z,
      by change Complex.normSq (z.val.2 0) + (n:ℝ)*Complex.normSq (z.val.1 0) ≤ n+1
         linarith only [h₂,Complex.normSq_nonneg (z.val.2 1)]⟩
  · intro hp
    obtain ⟨hx,hy,hy₁,he⟩ := hp
    let x := p.1
    let y := p.2
    let z : HirzAmbient :=
      (![↑(Real.sqrt y),↑(Real.sqrt (1-y))],
       ![↑(Real.sqrt x),↑(Real.sqrt ((n:ℝ)+1-x-(n:ℝ)*y))])
    have hs (t : ℝ) (ht : 0 ≤ t) : Complex.normSq (↑(Real.sqrt t) : ℂ) = t := by
      rw [Complex.normSq_ofReal,← sq,Real.sq_sqrt ht]
    have hys : 0 ≤ 1-y := sub_nonneg.mpr hy₁
    have hxs : 0 ≤ (n:ℝ)+1-x-(n:ℝ)*y := by
      change x+(n:ℝ)*y ≤ (n:ℝ)+1 at he
      linarith only [he]
    have hz : hirzConstraint n z = 0 := by
      apply Prod.ext
      · change Complex.normSq (↑(Real.sqrt y) : ℂ)+Complex.normSq (↑(Real.sqrt (1-y)) : ℂ)-1 = 0
        rw [hs y hy,hs (1-y) hys]
        ring
      · change Complex.normSq (↑(Real.sqrt x) : ℂ) +
          Complex.normSq (↑(Real.sqrt ((n:ℝ)+1-x-(n:ℝ)*y)) : ℂ) +
            (n:ℝ)*Complex.normSq (↑(Real.sqrt y) : ℂ)-((n:ℝ)+1) = 0
        rw [hs x hx,hs _ hxs,hs y hy]
        ring
    refine ⟨⟨z,hz⟩,?_⟩
    apply Prod.ext
    · change Complex.normSq (↑(Real.sqrt x) : ℂ) = x
      exact hs x hx
    · change Complex.normSq (↑(Real.sqrt y) : ℂ) = y
      exact hs y hy

theorem hirzQuotientMoment_range (n : ℕ) :
    range (hirzQuotientMoment n) = hirzTrapezoid n := by
  rw [← hirzMomentCoords_range]
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    induction q using Quotient.inductionOn with
    | _ z => exact ⟨z,rfl⟩
  · rintro ⟨z,rfl⟩
    exact ⟨Quotient.mk (hirzOrbitRel n) z,rfl⟩

end CannasHarness.Delzant.Ch29Hirzebruch
