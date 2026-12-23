import ShaBridge.Cohomology
import ShaBridge.Geometric
import ShaBridge.Places
import Mathlib.Algebra.Field.Shrink

/-!
# Finiteness of Ш for elliptic curves from finiteness for abelian varieties
-/

noncomputable section

open Field ContinuousCohomology CategoryTheory NumberField
open WeierstrassCurve Affine
open scoped Classical

namespace ShaBridge

universe u

section Closure

variable {K : Type u} [Field K] {k : Type} [Field k] (e : K ≃+* k)

lemma lift_surjective : Function.Surjective (lift (e : K →+* k)) := by
  let θ := lift (e : K →+* k)
  have h : (θ : AlgebraicClosure K →+* AlgebraicClosure k).IsIntegral := by
    intro y
    have hy : (algebraMap k (AlgebraicClosure k)).IsIntegralElem y :=
      Algebra.IsIntegral.isIntegral (R := k) y
    obtain ⟨p, hp, hy⟩ := hy
    refine ⟨(p.map (e.symm : k →+* K)).map (algebraMap K (AlgebraicClosure K)),
      (hp.map _).map _, ?_⟩
    rw [Polynomial.eval₂_map, Polynomial.eval₂_map]
    convert hy using 2
    ext x
    exact (lift_base (e : K →+* k) (e.symm x)).trans (by simp)
  exact (IsAlgClosed.ringHom_bijective_of_isIntegral θ h).2

lemma galois_surjective : Function.Surjective (absoluteGaloisGroup.map (e : K →+* k)) := by
  intro s₀
  let s : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := s₀
  let θ := RingEquiv.ofBijective (lift (e : K →+* k))
    ⟨(lift (e : K →+* k)).injective, lift_surjective e⟩
  have base (x : K) : θ (algebraMap K _ x) = algebraMap k _ (e x) := lift_base (e : K →+* k) x
  let g : absoluteGaloisGroup k := AlgEquiv.ofRingEquiv
    (f := (θ.symm.trans s.toRingEquiv).trans θ) (fun x => by
      obtain ⟨x, rfl⟩ := e.surjective x
      change θ (s (θ.symm _)) = _
      rw [← base, θ.symm_apply_apply]
      exact congrArg θ (s.commutes x))
  refine ⟨g, AlgEquiv.ext fun x => θ.injective ?_⟩
  refine (lift_action (e : K →+* k) g x).trans ?_
  change θ (s (θ.symm (θ x))) = θ (s x)
  rw [θ.symm_apply_apply]

end Closure

section Transfer

/-- Restriction of Galois elements along `e`. -/
def restr {K : Type u} [Field K] {k : Type} [Field k] (e : K ≃+* k) (g : SAV.GK k) :
    absoluteGaloisGroup K :=
  absoluteGaloisGroup.map (e : K →+* k) g

lemma restr_mul {K : Type u} [Field K] {k : Type} [Field k] (e : K ≃+* k) (g h : SAV.GK k) :
    restr e (g * h) = restr e g * restr e h :=
  map_mul (absoluteGaloisGroup.map (e : K →+* k)) g h

variable {K : Type u} [Field K] [NumberField K] {k : Type} [Field k] [NumberField k]
  (e : K ≃+* k) (W : WeierstrassCurve.Affine K) [W.IsElliptic]

/-- The abelian variety over `k` attached to `W`. -/
abbrev variety : SAV.AbVar k := abVar (smallCurve W (e : K →+* k))

/-- `geom` for the standard embedding of algebraic closures. -/
abbrev points : W.galoisRepresentation →+ (variety e W).Point (AlgebraicClosure k) :=
  geom W (e : K →+* k) (lift (e : K →+* k)) (lift_base (e : K →+* k))

omit [NumberField K] [NumberField k] in
lemma points_bijective : Function.Bijective (points e W) :=
  geom_bijective W _ _ _ (lift_surjective e)

omit [NumberField K] [NumberField k] in
lemma points_act (g : SAV.GK k) (P : W.galoisRepresentation) :
    points e W (W.galoisRepresentation.ρ (restr e g) P) =
      (variety e W).act g (points e W P) :=
  geom_act W _ _ _ (absoluteGaloisGroup.map (e : K →+* k) g).toAlgHom (SAV.galHom k g)
    (lift_action (e : K →+* k) g) P

local instance : DiscreteTopology W.galoisRepresentation := ⟨rfl⟩

/-- The crossed homomorphism of a class, moved to `k`. -/
def crossedHom (x : continuousCohomology 1 W.galoisRepresentation) : (variety e W).Z k :=
  ⟨fun g => points e W (eval (rep x) (restr e g)),
    ((IsLocallyConstant.iff_continuous _).2 ((eval (rep x)).continuous.comp
      (absoluteGaloisGroup.map (e : K →+* k)).continuous_toFun)).comp _,
    fun g h => by
      beta_reduce
      rw [restr_mul, crossed, map_add, points_act]⟩

omit [W.IsElliptic] in
lemma exists_completion (x : W.tateShafarevich) (v : SAV.Place k) :
    ∃ (L : Type u) (_ : Field L) (j : K →+* L) (b : L →+* v.Completion),
      (ContinuousCohomology.map (absoluteGaloisGroup.map j) (𝟙 _)
        (X := W.galoisRepresentation) 1).hom x.val = 0 ∧
      ∀ u : K, b (j u) = algebraMap k v.Completion (e u) := by
  cases v with
  | infinite v =>
    obtain ⟨b, hb⟩ := infinite_hom (e : K →+* k) v
    exact ⟨_, inferInstance, algebraMap K (v.comap (e : K →+* k)).Completion, b,
      AddSubgroup.mem_iInf.mp x.property.1 _, hb⟩
  | finite v =>
    obtain ⟨b, hb⟩ := finite_hom e v
    exact ⟨_, inferInstance, algebraMap K ((primeComap e v).adicCompletion K), b,
      AddSubgroup.mem_iInf.mp x.property.2 _, hb⟩

lemma mem_sha (x : W.tateShafarevich) :
    (variety e W).mkClass k (crossedHom e W x.val) ∈ (variety e W).Sha k := by
  rw [SAV.AbVar.mkClass_mem_Sha_iff]
  intro v
  obtain ⟨L, _, j, b, hx, hb⟩ := exists_completion e W x v
  let f := v.lift k
  obtain ⟨P, hP⟩ := local_coboundary x.val j hx b
    (f.top.toRingHom.comp (lift (e : K →+* k)))
    (fun u => by
      rw [RingHom.comp_apply, lift_base, hb]
      exact f.comm (e u))
    (fun g => restr e (f.res g))
    (fun g u => (congrArg f.top (lift_action (e : K →+* k) (f.res g) u)).trans
      (f.res_spec g _))
  refine ⟨(variety e W).map f.top (points e W P), Subtype.ext (funext fun g => ?_)⟩
  rw [SAV.AbVar.d_apply, SAV.AbVar.resZ_apply, ← (variety e W).map_act f g, ← map_sub,
    ← points_act, ← map_sub]
  exact congrArg (fun Q => (variety e W).map f.top (points e W Q)) (hP g).symm

/-- Ш of the curve injects into Ш of its abelian variety. -/
def toSha (x : W.tateShafarevich) : (variety e W).Sha k :=
  ⟨_, mem_sha e W x⟩

lemma toSha_injective : Function.Injective (toSha e W) := by
  intro x y h
  have hz : (variety e W).mkClass k (crossedHom e W x.val - crossedHom e W y.val) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val h
  obtain ⟨Q, hQ⟩ := ((variety e W).mkClass_eq_zero _).mp hz
  obtain ⟨P, rfl⟩ := (points_bijective e W).2 Q
  refine Subtype.ext (eq_of_sub P fun s => ?_)
  obtain ⟨g, rfl⟩ : ∃ g : SAV.GK k, restr e g = s := galois_surjective e s
  apply (points_bijective e W).1
  rw [map_sub, map_sub, points_act]
  exact congrArg (fun z : (variety e W).Z k => z.val g) hQ.symm

end Transfer

instance (K : Type u) [Field K] [NumberField K] : Countable K :=
  (Module.finBasis ℚ K).equivFun.injective.countable

/-- Finiteness of Ш for all abelian varieties over number fields in `Type` gives the MathDB
statement in every universe. -/
theorem target_of_abelianVarieties (h : SAV.Theorem1_2) : Problem.Target.{u} := by
  intro K _ _ W _
  let e : K ≃+* Shrink.{0} K := (Shrink.ringEquiv.{0} K).symm
  have : NumberField (Shrink.{0} K) := .of_ringEquiv K _ e
  have := h (Shrink.{0} K) (variety e W)
  exact Finite.of_injective (toSha e W) (toSha_injective e W)

end ShaBridge
