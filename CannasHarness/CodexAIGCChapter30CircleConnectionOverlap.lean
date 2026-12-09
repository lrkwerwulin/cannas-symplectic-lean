import CannasHarness.CodexAIGCChapter30CircleDifferentialFamily
import CannasHarness.CodexAIGCUnnumbered18Obstruction

set_option autoImplicit false
set_option warningAsError true
open Filter
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch30Chern
section LocalConnection
variable {E P F B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace E P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace B] [ChartedSpace F B]

private local instance : ChartedSpace (ℝ × E) (ℝ × P) := by
  change ChartedSpace (ModelProd ℝ E) (ℝ × P)
  infer_instance

private theorem eval₁_pullback_actual (s : B → P) (α : Form E P 1) (x : B) (v : F) :
    Form.eval₁ (Form.pullback s α) x v =
      Form.eval₁ α (s x) (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) s x v) := by
  unfold Form.eval₁ Form.pullback
  let d : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) s x
  change α (s x) (fun i : Fin 1 => d (![v] i)) = α (s x) ![d v]
  congr 1
  funext i
  fin_cases i
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Local gauge change for an actual invariant one-form whose value on
the standard radian orbit is n. In the period-one lift f the factor
is 2π*n; the book's normalization is handled below. -/
theorem invariantOneForm_gauge_eval
    (act : SmoothAction (EuclideanSpace ℝ (Fin 1)) Circle E P)
    (α : Form E P 1) (n : ℝ) (hi : ∀ g : Circle, Form.pullback (act.action g) α = α)
    (hn : ∀ p : P, Form.eval₁ α p
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun t : ℝ => act.action (Circle.exp t) p) 0 (1 : ℝ)) = n)
    (s₀ s₁ : B → P) (f : B → ℝ) (x : B)
    (hs : MDifferentiableAt 𝓘(ℝ,F) 𝓘(ℝ,E) s₀ x)
    (hf : MDifferentiableAt 𝓘(ℝ,F) 𝓘(ℝ,ℝ) f x)
    (he : s₁ =ᶠ[nhds x] fun y => act.action (Circle.exp (2*Real.pi*f y)) (s₀ y)) (v : F) :
    Form.eval₁ (Form.pullback s₁ α) x v =
      Form.eval₁ (Form.pullback s₀ α) x v +
        (@Mul.mul ℝ _ (2*Real.pi) (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,ℝ) f x v)) * n := by
  let k : ℝ := 2*Real.pi
  let a : Circle := Circle.exp (k*f x)
  let s : B → P := fun y => act.action a (s₀ y)
  let t : B → ℝ := fun y => k * (f y - f x)
  let U : ℝ × P → P := fun tp => act.action (Circle.exp tp.1) tp.2
  have ht0 : t x = 0 := by simp [t]
  have hU : ContMDiff 𝓘(ℝ,ℝ × E) 𝓘(ℝ,E) ∞ U :=
    act.smooth.comp (((contMDiff_circleExp (m := ∞)).comp contMDiff_fst).prodMk contMDiff_snd)
  have hfA : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (act.action a) := by
    exact act.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hsa : MDifferentiableAt 𝓘(ℝ,F) 𝓘(ℝ,E) s x :=
    (hfA.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)).comp x hs
  have hfsub : HasFDerivAt (fun z : ℝ => k*(z-f x))
      (k • ContinuousLinearMap.id ℝ ℝ) (f x) :=
    ((hasFDerivAt_id (𝕜 := ℝ) (x := f x)).sub_const (f x)).const_mul k
  have htd := hfsub.hasMFDerivAt.comp x hf.hasMFDerivAt
  have hte : (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,ℝ) t x v : ℝ) =
      @Mul.mul ℝ _ k (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,ℝ) f x v) :=
    DFunLike.congr_fun htd.mfderiv v
  have heu : s₁ =ᶠ[nhds x] fun y => U (t y,s y) := by
    filter_upwards [he] with y hy
    change s₁ y = act.action (Circle.exp (k*(f y-f x))) (act.action a (s₀ y))
    rw [← act.mul, ← Circle.exp_add]
    have ha : k*(f y-f x)+k*f x = k*f y := by ring
    change s₁ y = act.action (Circle.exp (k*(f y-f x)+k*f x)) (s₀ y)
    rwa [ha]
  have hvalue : s₁ x = s x := by
    have hx := he.eq_of_nhds
    exact hx
  have hUC (p : P) : U (0,p) = p := by simp [U,act.one]
  let q : P := s x
  let o : E := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun a : ℝ => U (a,q)) 0 (1 : ℝ)
  let ds : E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) s x v
  let dt : ℝ := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,ℝ) t x v
  have H := mfderiv_smoothFamily_apply U t s x
    (hU.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)) htd.mdifferentiableAt hsa v
  have hder : (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) s₁ x v : E) = dt • o + ds := by
    have hcomp := DFunLike.congr_fun (heu.mfderiv_eq (I:=𝓘(ℝ,F)) (I':=𝓘(ℝ,E))) v
    refine hcomp.trans ?_
    rw [ht0] at H
    have hid : (fun p : P => U (0,p)) = id := funext hUC
    rw [hid] at H
    simp only [mfderiv_id] at H
    exact H
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm (α q)
  have lEval (w : E) : L w = Form.eval₁ α q w := by
    change α q (fun _ => w) = α q ![w]
    congr 1
    funext i
    fin_cases i
    rfl
  have ho : L o = n := (lEval o).trans (hn q)
  have hsf : Form.eval₁ α q ds = Form.eval₁ (Form.pullback s₀ α) x v := by
    have hds := mfderiv_comp_apply x
      (hfA.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0) (x := s₀ x)) hs v
    change Form.eval₁ α q ((mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) (act.action a ∘ s₀) x) v) = _
    rw [hds]
    rw [← eval₁_pullback_actual (act.action a) α (s₀ x), hi a,
      eval₁_pullback_actual s₀]
  rw [eval₁_pullback_actual s₁]
  let w : E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) s₁ x v
  change Form.eval₁ α (s₁ x) w = _
  have hq : s₁ x = q := hvalue
  rw [hq]
  have hw : w = dt • o + ds := hder
  rw [hw,← lEval, map_add, map_smul, ho, smul_eq_mul,lEval,hsf,add_comm]
  exact congrArg (fun a => Form.eval₁ (Form.pullback s₀ α) x v + a*n) hte

/-- Book normalization: the actual period-one orbit velocity is assigned
the value one. Consequently the overlap correction has coefficient one. -/
theorem invariantOneForm_periodOneGauge_eval
    (act : SmoothAction (EuclideanSpace ℝ (Fin 1)) Circle E P)
    (α : Form E P 1) (hi : ∀ g : Circle, Form.pullback (act.action g) α = α)
    (hn : ∀ p : P, Form.eval₁ α p
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E)
        (fun t : ℝ => act.action (Circle.exp (2*Real.pi*t)) p) 0 (1 : ℝ)) = 1)
    (s₀ s₁ : B → P) (f : B → ℝ) (x : B)
    (hs : MDifferentiableAt 𝓘(ℝ,F) 𝓘(ℝ,E) s₀ x)
    (hf : MDifferentiableAt 𝓘(ℝ,F) 𝓘(ℝ,ℝ) f x)
    (he : s₁ =ᶠ[nhds x] fun y => act.action (Circle.exp (2*Real.pi*f y)) (s₀ y)) (v : F) :
    Form.eval₁ (Form.pullback s₁ α) x v =
      @Add.add ℝ _ (Form.eval₁ (Form.pullback s₀ α) x v)
        (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,ℝ) f x v) := by
  let k : ℝ := 2*Real.pi
  have hk : k ≠ 0 := by dsimp [k]; positivity
  have hr (p : P) : Form.eval₁ α p
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun t : ℝ => act.action (Circle.exp t) p) 0 (1 : ℝ)) = k⁻¹ := by
    let w : E := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun t : ℝ => act.action (Circle.exp t) p) 0 (1 : ℝ)
    have H := hn p
    rw [mfderiv_circleOrbit_scale] at H
    change Form.eval₁ α p (k • w) = 1 at H
    let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm (α p)
    have ev (z : E) : L z = Form.eval₁ α p z := by
      change α p (fun _ => z) = α p ![z]
      congr 1
      funext i
      fin_cases i
      rfl
    rw [← ev, map_smul, smul_eq_mul] at H
    change Form.eval₁ α p w = k⁻¹
    rw [← ev]
    exact (mul_eq_one_iff_inv_eq₀ hk).mp H |>.symm
  have H := invariantOneForm_gauge_eval act α k⁻¹ hi hr s₀ s₁ f x hs hf he v
  let z : ℝ := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,ℝ) f x v
  change _ = _ + (k*z)*k⁻¹ at H
  change _ = _ + z
  have hz : (k*z)*k⁻¹ = z := by field_simp
  rwa [hz] at H

/-- Genuine principal-chart overlap formula: the local pullback difference
is the actual differential of the native transition lift (evaluation). -/
theorem principalConnection_pullbackDifference_eval
    {act : SmoothAction (EuclideanSpace ℝ (Fin 1)) Circle E P} {π : P → B}
    {ι : Type*} {C : ι → PrincipalChart (F := F) act π}
    (h : IsPrincipalBundle (F := F) act π) (f : RealTransitionLifts C)
    (α : Form E P 1) (hi : ∀ g : Circle, Form.pullback (act.action g) α = α)
    (hn : ∀ p : P, Form.eval₁ α p
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E)
        (fun t : ℝ => act.action (Circle.exp (2*Real.pi*t)) p) 0 (1 : ℝ)) = 1)
    (i j : ι) (x : B) (hx : x ∈ (C i).patch ∩ (C j).patch) (v : F) :
    @Sub.sub ℝ _ (Form.eval₁ (Form.pullback (C j).section α) x v)
      (Form.eval₁ (Form.pullback (C i).section α) x v) =
      mfderiv 𝓘(ℝ,F) 𝓘(ℝ,ℝ) (f.coeff i j) x v := by
  have hU := (C i).open_patch.inter (C j).open_patch
  have hs : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ (C i).section x := by
    have ht := (C i).section_target hx.1
    exact (((C i).smooth_inv _ ht).contMDiffAt ((C i).chart.open_target.mem_nhds ht)).comp x
      ((contMDiff_id.prodMk contMDiff_const :
        ContMDiff 𝓘(ℝ,F) (𝓘(ℝ,F).prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 1))) ∞
          (fun y : B => (y,(1:Circle)))).contMDiffAt)
  have ht := ((f.contMDiffOn_standardCircle i j x hx).contMDiffAt
    (hU.mem_nhds hx)).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have he : (C j).section =ᶠ[nhds x] fun y =>
      act.action (Circle.exp (2*Real.pi*f.coeff i j y)) ((C i).section y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [f.lift i j y hy.1 hy.2]
    exact (transition_action h (C i) (C j) hy.1 hy.2).symm
  have H := invariantOneForm_periodOneGauge_eval act α hi hn _ _ _ x
    (hs.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)) ht he v
  let z : ℝ := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,ℝ) (f.coeff i j) x v
  change _ - _ = z
  change _ = _ + z at H
  rw [H]
  abel

/-- The overlap equation in the native one-form type. -/
theorem principalConnection_pullbackDifference
    [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ B]
    {act : SmoothAction (EuclideanSpace ℝ (Fin 1)) Circle E P} {π : P → B}
    {ι : Type*} {C : ι → PrincipalChart (F := F) act π}
    (h : IsPrincipalBundle (F := F) act π) (f : RealTransitionLifts C)
    (α : Form E P 1) (hi : ∀ g : Circle, Form.pullback (act.action g) α = α)
    (hn : ∀ p : P, Form.eval₁ α p
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E)
        (fun t : ℝ => act.action (Circle.exp (2*Real.pi*t)) p) 0 (1 : ℝ)) = 1)
    (i j : ι) (x : B) (hx : x ∈ (C i).patch ∩ (C j).patch) :
    (Form.pullback (E := F) (C j).section α x - Form.pullback (E := F) (C i).section α x) =
      scalarDifferentialForm (f.coeff i j) x := by
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : ![v 0] = v := by
    funext k
    fin_cases k
    rfl
  have hval := principalConnection_pullbackDifference_eval h f α hi hn i j x hx (v 0)
  unfold Form.eval₁ at hval
  rw [hv] at hval
  exact hval

#print axioms principalConnection_pullbackDifference
#print axioms principalConnection_pullbackDifference_eval
#print axioms invariantOneForm_periodOneGauge_eval
#print axioms invariantOneForm_gauge_eval
end LocalConnection
end CannasHarness.Smooth.Ch30Chern
