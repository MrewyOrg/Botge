package io.github.mrewyorg.botge.core.auth

/** The session has no usable tokens; the user must log in again. */
public class SignedOutException : Exception("Signed out")
