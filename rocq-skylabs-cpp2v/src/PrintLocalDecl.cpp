/*
 * Copyright (c) 2020-2024 BlueRock Security, Inc.
 * This software is distributed under the terms of the BedRock Open-Source
 * License. See the LICENSE-BedRock file in the repository root for details.
 */
#include "ClangPrinter.hpp"
#include "CoqPrinter.hpp"
#include "DeclVisitorWithArgs.h"
#include "Formatter.hpp"
#include "Logging.hpp"
#include "OpaqueNames.hpp"
#include "clang/AST/ExprCXX.h"
#include "clang/Frontend/CompilerInstance.h"

using namespace clang;

class PrintLocalDecl : public ConstDeclVisitorArgs<PrintLocalDecl, bool> {
public:
    PrintLocalDecl(CoqPrinter &print, ClangPrinter &cprint, OpaqueNames &names,
                   bool allow_hoist)
        : print(print), cprint(cprint), names(names), allow_hoist(allow_hoist) {
    }

private:
    CoqPrinter &print;
    ClangPrinter &cprint;
    OpaqueNames &names;
    bool allow_hoist;

    static void collectExtendedTemporaries(
        const Expr *expr, const ValueDecl *owner,
        llvm::SmallVectorImpl<const MaterializeTemporaryExpr *> &out) {
        if (!expr)
            return;
        if (auto *ewc = dyn_cast<ExprWithCleanups>(expr)) {
            collectExtendedTemporaries(ewc->getSubExpr(), owner, out);
        } else if (auto *mte = dyn_cast<MaterializeTemporaryExpr>(expr)) {
            if (mte->getExtendingDecl() == owner) {
                collectExtendedTemporaries(mte->getSubExpr(), owner, out);
                out.push_back(mte);
            }
        } else if (auto *bte = dyn_cast<CXXBindTemporaryExpr>(expr)) {
            collectExtendedTemporaries(bte->getSubExpr(), owner, out);
        } else if (auto *pe = dyn_cast<ParenExpr>(expr)) {
            collectExtendedTemporaries(pe->getSubExpr(), owner, out);
        } else if (auto *ce = dyn_cast<CastExpr>(expr)) {
            collectExtendedTemporaries(ce->getSubExpr(), owner, out);
        } else if (auto *sil = dyn_cast<CXXStdInitializerListExpr>(expr)) {
            collectExtendedTemporaries(sil->getSubExpr(), owner, out);
        } else if (auto *ile = dyn_cast<InitListExpr>(expr)) {
            if (ile->getNumInits() == 1) {
                collectExtendedTemporaries(ile->getInit(0), owner, out);
            }
        } else if (auto *me = dyn_cast<MemberExpr>(expr)) {
            collectExtendedTemporaries(me->getBase(), owner, out);
        } else if (auto *ase = dyn_cast<ArraySubscriptExpr>(expr)) {
            collectExtendedTemporaries(ase->getBase(), owner, out);
        }
    }

    void hoistExtendedTemporaries(const VarDecl *decl) {
        if (!allow_hoist || decl->hasExternalStorage() || decl->isStaticLocal())
            return;
        const Expr *init = decl->getInit();
        if (!init)
            return;
        llvm::SmallVector<const MaterializeTemporaryExpr *, 4> hoisted;
        collectExtendedTemporaries(init, decl, hoisted);
        for (const MaterializeTemporaryExpr *mte : hoisted) {
            std::string name = cprint.nextMteName();
            auto var_ty = mte->getSubExpr()->getType();
            print.ctor("Dvar");
            print.str(name) << fmt::nbsp;
            cprint.printQualType(print, var_ty, loc::of(mte));
            print.output() << fmt::nbsp;
            print.some();
            cprint.printExpr(print, mte->getSubExpr(), names);
            print.end_ctor();
            print.end_ctor();
            print.cons();
            names.add_extended_temp(mte, std::move(name), var_ty);
        }
    }

    CXXDestructorDecl *get_dtor(QualType qt) {
        if (auto rd = qt->getAsCXXRecordDecl()) {
            return rd->getDestructor();
        } else if (auto ary = qt->getAsArrayTypeUnsafe()) {
            return get_dtor(ary->getElementType());
        } else {
            return nullptr;
        }
    }

    void printDestructor(QualType qt) {
        // TODO when destructors move to classes, we can change this
        if (auto dest = get_dtor(qt)) {
            print.some();
            cprint.printName(print, *dest);
            print.end_ctor();
        } else {
            print.none();
        }
    }

public:
    bool Visit(const Decl *decl) {
        if (decl->isInvalidDecl()) {
            print.output() << "Derror";
            return true;
        } else
            return ConstDeclVisitorArgs<PrintLocalDecl, bool>::Visit(decl);
    }

    bool VisitVarDecl(const VarDecl *decl) {
        // TODO: The following seems to be unsupported by parser.v
        if (decl->hasExternalStorage()) {
            return false;

        } else if (decl->isStaticLocal()) {
            bool thread_safe =
                cprint.getCompiler().getLangOpts().ThreadsafeStatics;
            print.ctor("Dinit");
            print.output() << fmt::BOOL(thread_safe) << fmt::nbsp;
            cprint.printName(print, *decl);
            print.output() << fmt::nbsp;
        } else {
            hoistExtendedTemporaries(decl);
            print.ctor("Dvar");
            print.str(decl->getNameAsString()) << fmt::nbsp;
        }

        auto declty = decl->getType();
        cprint.printQualType(print, declty, loc::of(decl));
        print.output() << fmt::nbsp;

        if (auto init = decl->getInit()) {
            print.some();
            cprint.printExpr(print, init, names);
            print.end_ctor();
        } else {
            print.none();
        }

        print.end_ctor();
        return true;
    }

    bool VisitTypeDecl(const TypeDecl *decl) {
        using namespace logging;
        debug() << "local type declarations are (currently) not well supported "
                << decl->getDeclKindName() << " (at "
                << cprint.sourceRange(decl->getSourceRange()) << ")\n";
        return false;
    }

    bool VisitStaticAssertDecl(const StaticAssertDecl *decl) { return false; }

    bool VisitDecl(const Decl *decl) {
        using namespace logging;
        debug() << "unexpected local declaration while printing local decl "
                << decl->getDeclKindName() << " (at "
                << cprint.sourceRange(decl->getSourceRange()) << ")\n";
        return false;
    }

    bool VisitDecompositionDecl(const DecompositionDecl *decl) {
        hoistExtendedTemporaries(decl);
        print.ctor("Ddecompose");

        cprint.printExpr(print, decl->getInit(), names);

        int index = names.push_anon(decl);
        print.output() << fmt::nbsp << "(localname.anon " << index << ")";

        print.output() << fmt::nbsp;

        print.list(decl->bindings(), [&](const BindingDecl *b) -> void {
            if (auto *var = b->getHoldingVar()) {
                guard::ctor _{print, "Bvar"};
                print.str(var->getName()) << fmt::nbsp;
                auto declty = var->getType();
                cprint.printQualType(print, declty, loc::of(decl)) << fmt::nbsp;

                auto init = var->getInit();
                always_assert(init &&
                              "binding variables must have initializers");
                cprint.printExpr(print, init, names);
            } else {
                // If there is no holding variable, then there is no allocation
                // here.
                guard::ctor _{print, "Bbind"};
                print.str(b->getName()) << fmt::nbsp;
                cprint.printQualType(print, b->getType(), loc::of(b))
                    << fmt::nbsp;
                cprint.printExpr(print, b->getBinding(), names);
            }
        });

        names.pop_anon(decl);

        print.end_ctor();
        return true;
    }
};

bool ClangPrinter::printLocalDecl(CoqPrinter &print, const clang::Decl *decl,
                                  bool allow_hoist) {
    if (trace(Trace::Local))
        trace("printLocalDecl", loc::of(decl));
    OpaqueNames names;
    return PrintLocalDecl{print, *this, names, allow_hoist}.Visit(decl);
}
