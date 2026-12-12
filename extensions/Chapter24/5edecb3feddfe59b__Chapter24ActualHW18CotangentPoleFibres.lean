import CannasHarness.Chapter24ActualHW18AxialCotangentAction

/-! The actual two round pole fibres. Every covector over a pole has
J = 0, but a nonzero covector has trivial stabilizer: the cotangent
lift is the dual of a genuine planar rotation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff InnerProductSpace
open Bundle Function Metric
namespace CannasHarness.Smooth.Ch24HW18

local instance poleSphereFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "I" => 𝓡 2
local notation "JE" => 𝓘(ℝ,Ambient)

def northPole : Sphere :=
  ⟨EuclideanSpace.single (2 : Fin 3) (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩

def southPole : Sphere :=
  ⟨EuclideanSpace.single (2 : Fin 3) (-1 : ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩

theorem northPole_horizontal : horizontal northPole = 0 := by
  apply Complex.ext <;> simp [horizontal,northPole]

theorem southPole_horizontal : horizontal southPole = 0 := by
  apply Complex.ext <;> simp [horizontal,southPole]

theorem axial_is_north_or_south (q : Sphere) :
    horizontal q = 0 ↔ q = northPole ∨ q = southPole := by
  constructor
  · intro hq
    have h := horizontal_norm_split q.val
    have hn : ‖q.val‖ = 1 := mem_sphere_zero_iff_norm.mp q.property
    rw [hn,one_pow,hq,map_zero,zero_add] at h
    have hz := (sq_eq_sq_iff_eq_or_eq_neg (a := q.val 2) (b := (1 : ℝ))).1
        (h.symm.trans (one_pow 2).symm)
    rcases hz with hp | hp
    · left
      apply Subtype.ext
      exact ambient_ext (hq.trans northPole_horizontal.symm) (by simpa [northPole] using hp)
    · right
      apply Subtype.ext
      exact ambient_ext (hq.trans southPole_horizontal.symm) (by simpa [southPole] using hp)
  · rintro (rfl|rfl)
    · exact northPole_horizontal
    · exact southPole_horizontal

private theorem horizontal_add (x y : Ambient) :
    horizontal (x+y) = horizontal x + horizontal y := by
  apply Complex.ext <;> rfl

private theorem horizontal_smul (a : ℝ) (x : Ambient) :
    horizontal (a • x) = a • horizontal x := by
  apply Complex.ext <;> simp [horizontal]

def ambientTurnCLM (g : Circle) : Ambient →L[ℝ] Ambient :=
  LinearMap.toContinuousLinearMap
    { toFun := ambientTurn (g : ℂ)
      map_add' := by
        intro x y
        apply ambient_ext
        · simp only [horizontal_turn,horizontal_add,mul_add]
        · rfl
      map_smul' := by
        intro a x
        apply ambient_ext
        · simp only [horizontal_turn,horizontal_smul,RingHom.id_apply]
          exact mul_smul_comm _ _ _
        · rfl }

theorem ambientTurnCLM_apply (g : Circle) (x : Ambient) : ambientTurnCLM g x = ambientTurn g x := rfl

def sphereInclusionDerivative (q : Sphere) : Model →L[ℝ] Ambient :=
  mfderiv I JE (fun y : Sphere => y.val) q

theorem sphereInclusionDerivative_injective (q : Sphere) :
    Function.Injective (sphereInclusionDerivative q) :=
  mfderiv_coe_sphere_injective (n := 2) q

theorem sphereInclusionDerivative_turn (g : Circle) (q : Sphere) :
    (sphereInclusionDerivative (sphereTurn g q)).comp (sphereTurnDerivative g q) =
      (ambientTurnCLM g).comp (sphereInclusionDerivative q) := by
  let f : Sphere → Ambient := Subtype.val
  let A := ambientTurnCLM g
  have hf : ContMDiff I JE ∞ f := contMDiff_coe_sphere
  have hs : MDifferentiableAt I I (sphereTurn g) q :=
    (sphereTurn_smooth g).contMDiffAt.mdifferentiableAt (by simp)
  have H₁ := mfderiv_comp q (hf.contMDiffAt.mdifferentiableAt (by simp)) hs
  have hA : MDifferentiableAt JE JE A (f q) :=
    A.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have H₂ := mfderiv_comp q hA (hf.contMDiffAt.mdifferentiableAt (by simp))
  have hA' : mfderiv JE JE A (f q) = A := by
    rw [mfderiv_eq_fderiv]
    exact A.hasFDerivAt.fderiv
  rw [hA'] at H₂
  exact H₁.symm.trans H₂

theorem sphereInclusionDerivative_vertical_zero_at_poles (q : Sphere) (hq : horizontal q = 0)
    (u : Model) : (sphereInclusionDerivative q u) 2 = 0 := by
  let w := sphereInclusionDerivative q u
  have hw : w ∈ (ℝ ∙ (q : Ambient))ᗮ := by
    rw [← range_mfderiv_coe_sphere (n := 2) q]
    exact ⟨u,rfl⟩
  have hh := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw
  have hx : q.val 0 = 0 := congrArg Complex.re hq
  have hy : q.val 1 = 0 := congrArg Complex.im hq
  have hz : q.val 2 ≠ 0 := by
    intro hz
    have hn : ‖q.val‖ = 1 := mem_sphere_zero_iff_norm.mp q.property
    have he := horizontal_norm_split q.val
    rw [hn,one_pow,hq,hz] at he
    norm_num at he
  rw [PiLp.inner_apply] at hh
  simp only [Real.inner_apply] at hh
  rw [Fin.sum_univ_three,hx,hy,zero_mul,zero_mul,zero_add,zero_add] at hh
  exact (mul_eq_zero.mp hh).resolve_left hz

theorem sphereTurnDerivative_fixed_zero_at_poles (q : Sphere) (hq : horizontal q = 0)
    (g : Circle) (hg : g ≠ 1) (v : Model) (hv : sphereTurnDerivative g q v = v) : v = 0 := by
  let w := sphereInclusionDerivative q v
  have h := congrArg (fun L : Model →L[ℝ] Ambient => L v) (sphereInclusionDerivative_turn g q)
  change sphereInclusionDerivative (sphereTurn g q) (sphereTurnDerivative g q v) =
    ambientTurn g w at h
  rw [sphereTurn_fixes_axial q hq g,hv] at h
  have hh : horizontal w = 0 := by
    by_contra hn
    have h' := congrArg horizontal h
    rw [horizontal_turn] at h'
    have hg' : (g : ℂ) = 1 := mul_right_cancel₀ hn (h'.symm.trans (one_mul _).symm)
    exact hg (Subtype.ext hg')
  have hw : w = 0 := ambient_ext hh (sphereInclusionDerivative_vertical_zero_at_poles q hq v)
  apply sphereInclusionDerivative_injective q
  rwa [(sphereInclusionDerivative q).map_zero]

theorem cotangentTurn_fixed_iff_pole_covector_zero (p : Phase) (hp : horizontal p.proj = 0)
    (g : Circle) (hg : g ≠ 1) : cotangentTurn g p = p ↔ (show DualModel from p.snd) = 0 := by
  let q := p.proj
  let α : DualModel := p.snd
  let D := sphereTurnDerivative g⁻¹ q
  constructor
  · intro h
    have hfix := congrArg (fun w : Phase => (show DualModel from w.snd)) h
    change α.comp (sphereTurnDerivative g⁻¹ (sphereTurn g q)) = α at hfix
    rw [sphereTurn_fixes_axial q hp g] at hfix
    let L : Model →L[ℝ] Model := D - ContinuousLinearMap.id ℝ Model
    have hk (u : Model) (hu : L u = 0) : u = 0 := by
      have hv : D u = u := sub_eq_zero.mp hu
      have hi : g⁻¹ ≠ 1 := by simpa using hg
      exact sphereTurnDerivative_fixed_zero_at_poles q hp g⁻¹ hi u hv
    have hi : Function.Injective L.toLinearMap := by
      intro a b hab
      apply sub_eq_zero.mp
      apply hk (a-b)
      rw [L.map_sub,show L a = L b from hab,sub_self]
    have hs : Function.Surjective L.toLinearMap := LinearMap.injective_iff_surjective.mp hi
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨u,hu⟩ := hs v
    have hα := congrArg (fun A : DualModel => A u) hfix
    calc
      α v = α (L u) := congrArg α hu.symm
      _ = α (D u) - α u := α.map_sub _ _
      _ = 0 := by rw [show α (D u) = α u from hα,sub_self]
  · intro h
    refine Bundle.TotalSpace.ext (sphereTurn_fixes_axial q hp g) ?_
    have he : α.comp (sphereTurnDerivative g⁻¹ (sphereTurn g q)) = α := by
      change α = 0 at h
      rw [h,ContinuousLinearMap.zero_comp]
    exact heq_of_eq he

theorem cotangentTurn_fixes_zero_at_poles (p : Phase) (hp : horizontal p.proj = 0)
    (hα : (show DualModel from p.snd) = 0) (g : Circle) : cotangentTurn g p = p := by
  by_cases hg : g = 1
  · exact hg ▸ cotangentTurn_one p
  · exact (cotangentTurn_fixed_iff_pole_covector_zero p hp g hg).mpr hα

#print axioms axial_is_north_or_south
#print axioms sphereInclusionDerivative_turn
#print axioms sphereTurnDerivative_fixed_zero_at_poles
#print axioms cotangentTurn_fixed_iff_pole_covector_zero
end CannasHarness.Smooth.Ch24HW18
