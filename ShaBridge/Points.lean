import OAI.NumberTheory.ShaAV.Statement.Restrict
import OAI.NumberTheory.Transcendence.Modularity.EC.AV
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageGroupObj
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageDimension

/-!
# The abelian variety of a Weierstrass equation, and its geometric points
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Modularity

namespace ShaBridge

variable {k : Type} [Field k] (E : EC k)

/-- The projective Weierstrass model with its group law, as an abelian variety. -/
def abVar : SAV.AbVar k where
  sch := E.agp.over
  proper := E.av.proper
  integral := E.av.toGood.geomIntegral
  group := E.agp.overGrp

variable {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- Points of `abVar E` over `R` are the projective points over `R`. -/
def pointEquiv (R : Type) [CommRing R] [Algebra k R] :
    (E.map (algebraMap k R)).Pt ≃+ (abVar E).Point R :=
  (E.agpPoints (algebraMap k R)).symm.trans <| AddEquiv.symm
    { toEquiv := Additive.toMul.trans (E.agp.evalOver (Sp.pt (algebraMap k R)))
      map_add' := fun x y => E.agp.evalOver_mul x.toMul y.toMul }

lemma pointEquiv_left (P : (E.map (algebraMap k R)).Pt) :
    (pointEquiv E R P).toMul.left = (E.lift (algebraMap k R) P).hom := rfl

lemma algebraMap_map (f : R →ₐ[k] S) :
    (E.map (algebraMap k R)).map f.toRingHom = E.map (algebraMap k S) := by
  rw [EC.map_map]
  exact congrArg E.map f.comp_algebraMap

omit [Algebra k R] [Algebra k S] in
lemma lift_mapTo {i : k →+* R} {j : k →+* S} (f : R →+* S) (h : f.comp i = j)
    (P : (E.map i).Pt) (e : (E.map i).map f = E.map j) :
    E.lift j (P.mapTo f e) = (E.lift i P).map f := by
  subst h
  exact (E.map_lift _ P f).symm

lemma map_pointEquiv (f : R →ₐ[k] S) (P : (E.map (algebraMap k R)).Pt) :
    (abVar E).map f (pointEquiv E R P) =
      pointEquiv E S (P.mapTo f.toRingHom (algebraMap_map E f)) := by
  apply Additive.toMul.injective
  ext1
  exact (congrArg Scheme.pt.hom (lift_mapTo E f.toRingHom f.comp_algebraMap P _)).symm

section Affine

variable {F L : Type} [Field F] [Field L]

lemma affineEquiv_symm_some (C : EC F) [DecidableEq F] (x y : F) (h : C.toAffine.Nonsingular x y) :
    C.affineEquiv.symm (.some x y h) = C.aff x y h.1 := by
  rw [AddEquiv.symm_apply_eq, EC.affineEquiv_aff]

lemma aff_mapTo (C : EC F) {D : EC L} (f : F →+* L) (e : C.map f = D) (x y : F)
    (h : C.toAffine.Equation x y) (h' : D.toAffine.Equation (f x) (f y)) :
    (C.aff x y h).mapTo f e = D.aff (f x) (f y) h' := by
  refine ((C.rep_aff x y h).mapTo f e).unique ?_
  convert D.rep_aff (f x) (f y) h' using 1
  ext i
  fin_cases i <;> simp

lemma aff_congr (C : EC F) {x y x' y' : F} (hx : x = x') (hy : y = y')
    (h : C.toAffine.Equation x y) (h' : C.toAffine.Equation x' y') :
    C.aff x y h = C.aff x' y' h' := by
  subst hx hy
  rfl

end Affine

end ShaBridge
